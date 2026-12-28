(** * The runtime map and store across D-Case

    Lean [Results/StoreFresh.lean] ([StoreWF.freshM], [MEnv.extendList_*]),
    [Results/PreservationCA.lean] ([ca_facts], [extend_new], [extend_old],
    [extend_cases], [extend_mono], [MEnv.WF.extend], [case_entry_vwf]) and the
    case item of [Results/AllocPosStep.lean]. TeX: the paragraphs "One
    datatype, one selected clause", "Formation", "Store well-formedness" and
    "The sort of the location map" of lem:preservation-ca's proof, and
    lem:allocpos-step, item allocstep:case.

    D-Case at the scrutinee [ls] ([ρs = loc_pos ls]), tag [K] at index [i],
    [(K τs) ∈ Ctors(τ)], [n = |τs|], [m = num_factored τs τ], fresh atoms
    [Lfs]: [M'' = {L_{f,h}^{ρ_h} ↦ c_h | h ≤ n} ∪ M] and
    [Σ'' = Σ ∪ {L_{f,h}^{ρ_h} | h ≤ n}]; [S], [Θ], [C], [A], [N], [U] do not
    move. [ρ_h] is [ρs.(K,h)] at [h ≤ m] and [ρs] beyond ([case_pos]); [c_h]
    is the starting cursor [cj h] at [h ≤ m] and [f (h-m-1)] beyond
    ([case_start]), its traversal ending at [g h], [f (h-m)] ([case_end]). The
    binding is the start. The atoms are fresh, the positions are not: they
    are already allocated through the scrutinee's key, and several new keys
    may share [ρs].

    - The map ([case_map_*], [case_mres_*]): a binding of [M''] is [M]'s or a
      new key; [M''] agrees with [M] off [Lfs] ([case_agree]); a resolution on
      [L_{f,h}] is the projection of [c_h] along a path of the field's type.
    - One datatype ([case_scrutinee_tyat], [case_facts]): swf:complete at the
      scrutinee gives a traversal from the cursor the step resolves, whose tag
      is the step's, so [K] is declared in the scrutinee's type at the one
      field vector (item 1 of [⊢data]).
    - The field types ([case_tyat]) and the starting traversals
      ([case_start_vwf]), from the step's own premises ([CaseCursors]).
    - lem:allocpos-step, item case ([lem_allocpos_step_case]): the allocated
      positions do not move, every new key's cone lying in the scrutinee's. The
      write log carries over ([case_wlog]). Formation: [case_mwf].
    - The clauses. [storewf_off] is the general statement (Lean
      [StoreWF.freshM]): a map agreeing with [M] off atoms the components do
      not name, allocating no new position and asked awf:unstarted directly,
      keeps all fourteen. No clause but swf:complete reads [Σ], and no frontier
      totality is used. [storewf_case] applies it: awf:unstarted holds at
      [M''] because every new key stands in the scrutinee's region, which
      swf:complete and the input's awf:unstarted exclude as a [φ] key
      ([case_unstarted]); swf:complete holds at the new members by
      [case_start_vwf] ([case_complete]); swf:claims-disjoint is read at [U]'s
      own members, the fresh locations never entering [U].

    Hypotheses of [storewf_case]: [⊢data], the map's formation, the old store
    well-formedness, the scrutinee's membership in [Σ], the step's resolution,
    tag read and [CaseCursors], and distinct atoms fresh for [M], [Σ], [C],
    [A], [N], [U]. The scrutinee's type is read from swf:complete, so no typing
    premise is needed; the write log is not used. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax Names
  Envs Resolve Results.Resolve StoreView Traversal Results.VWFMeta Typing Chains Alloc Results.Alloc StoreWF Coherent
  Results.Coherent Results.AllocPosCone Results.MapFresh Prepare Dynamic Results.Dynamic Results.StoreTags
  Results.StoreField.

(** Binder [h]'s end cursor (one-based): [g h] at [h ≤ m], [f (h-m)] beyond. *)
Definition case_end (g f : nat → cursor) (m h : nat) : cursor := if decide (h ≤ m) then g h else f (h - m).

(** D-Case's premises that speak of the field traversals. *)
Record CaseCursors (DD : Decls) (S : Store) (ρs : Pos) (K : Con) (τ : Ty) (τs : list Ty) (n m : nat)
    (g f : nat → cursor) (τf : nat → Ty) (cj : nat → cursor) : Prop := {
  cs_ctor : InCtors DD τ K τs;
  cs_n : n = length τs;
  cs_m : m = num_factored τs τ;
  cs_field : ∀ j, 1 ≤ j → j ≤ m → τs !! (j - 1) = Some (τf j);
  cs_fac : ∀ j, 1 ≤ j → j ≤ m → VWF DD S (pos_child ρs (MkKey K j)) (cj j) (τf j) (g j);
  cs_self : ∀ k, 1 ≤ k → k ≤ n - m → VWF DD S ρs (f (k - 1)) τ (f k);
}.

(** The step's picks are distinct and fresh for [M]. *)
Lemma case_picks Θ S M E r FD Lfs :
  FreshPicks Θ S M E r FD (NAtom <$> Lfs) → NoDup Lfs ∧ ∀ a, a ∈ Lfs → NAtom a ∉ menv_names M.
Proof.
  intros [Hnd Hf]. rewrite Forall_forall in Hf. split; [by eapply NoDup_fmap_1|]. intros a Ha Hn.
  destruct (Hf (NAtom a) ltac:(by apply elem_of_list_fmap_1)) as [Hf' _]. apply Hf'.
  unfold transition_names. rewrite !elem_of_app. right. by left.
Qed.

(** ** The vectors *)

Lemma case_pos_region ρs K m h : pos_region (case_pos ρs K m h) = pos_region ρs.
Proof. unfold case_pos. by destruct (decide _). Qed.

Lemma case_pos_below ρs K m h : ∃ π, case_pos ρs K m h = pos_extend ρs π.
Proof.
  unfold case_pos. destruct (decide _); [by eexists|]. exists []. by rewrite pos_extend_nil.
Qed.

Lemma case_poss_lookup ρs K m n h ρ : case_poss ρs K m n !! h = Some ρ ↔ h < n ∧ ρ = case_pos ρs K m (S h).
Proof.
  unfold case_poss. rewrite list_lookup_fmap. split.
  - destruct (seq 1 n !! h) as [x|] eqn:E; [|done]. simpl. intros [= <-].
    apply lookup_seq in E as [-> Hh]. by split.
  - intros [Hh ->]. by rewrite lookup_seq_lt.
Qed.

Lemma case_starts_lookup cj f m n h c : case_starts cj f m n !! h = Some c ↔ h < n ∧ c = case_start cj f m (S h).
Proof.
  unfold case_starts. rewrite list_lookup_fmap. split.
  - destruct (seq 1 n !! h) as [x|] eqn:E; [|done]. simpl. intros [= <-].
    apply lookup_seq in E as [-> Hh]. by split.
  - intros [Hh ->]. by rewrite lookup_seq_lt.
Qed.

Lemma case_pos_eta (ρ : Pos) : MkPos (pos_region ρ) (pos_path ρ) = ρ.
Proof. by destruct ρ. Qed.

Lemma case_loc_eta (l : Loc) : MkLoc (loc_atom l) (loc_pos l) = l.
Proof. by destruct l. Qed.

(** ** The map *)

Section map.
  Context (Lfs : list Atom) (ρs : Pos) (K : Con) (m n : nat) (cj f : nat → cursor).

  Local Notation binds := (list_to_map (case_binds Lfs (case_poss ρs K m n) (case_starts cj f m n)) : MEnv).

  (** A new binding is at some index. *)
  Lemma case_binds_cases l c :
    binds !! l = Some c →
    ∃ h L, Lfs !! h = Some L ∧ l = MkLoc L (case_pos ρs K m (S h)) ∧ c = case_start cj f m (S h).
  Proof.
    intros Hl. apply elem_of_list_to_map_2, elem_of_list_lookup in Hl as (h & Hh).
    unfold case_binds in Hh. apply lookup_zip_with_Some in Hh as (l' & c' & [= <- <-] & Hl' & Hc').
    apply lookup_zip_with_Some in Hl' as (L & ρ & -> & HL & Hρ).
    apply case_poss_lookup in Hρ as [_ ->]. apply case_starts_lookup in Hc' as [_ ->].
    by exists h, L.
  Qed.

  (** Each index binds its key to its starting cursor. *)
  Lemma case_binds_new h L :
    length Lfs = n → NoDup Lfs → Lfs !! h = Some L →
    binds !! MkLoc L (case_pos ρs K m (S h)) = Some (case_start cj f m (S h)).
  Proof.
    intros Hlen Hnd HL. pose proof (lookup_lt_Some _ _ _ HL) as Hh.
    apply elem_of_list_to_map_1.
    - rewrite case_binds_keys by (rewrite ?length_case_poss, ?length_case_starts; lia).
      apply NoDup_zip_with_MkLoc; [done|rewrite length_case_poss; lia].
    - apply elem_of_list_lookup. exists h. unfold case_binds. apply lookup_zip_with_Some.
      exists (MkLoc L (case_pos ρs K m (S h))), (case_start cj f m (S h)). split_and!; [done| |].
      + apply lookup_zip_with_Some. exists L, (case_pos ρs K m (S h)). split_and!; [done|done|].
        apply case_poss_lookup. split; [lia|done].
      + apply case_starts_lookup. split; [lia|done].
  Qed.

  (** A binding of [M''] is [M]'s or a new key. *)
  Lemma case_map_cases (M : MEnv) l c :
    (binds ∪ M) !! l = Some c →
    M !! l = Some c ∨ ∃ h L, Lfs !! h = Some L ∧ l = MkLoc L (case_pos ρs K m (S h)) ∧ c = case_start cj f m (S h).
  Proof.
    intros Hl. apply lookup_union_Some_raw in Hl as [Hl|[_ Hl]]; [right; by apply case_binds_cases|by left].
  Qed.

  Lemma case_map_new (M : MEnv) h L :
    length Lfs = n → NoDup Lfs → Lfs !! h = Some L →
    (binds ∪ M) !! MkLoc L (case_pos ρs K m (S h)) = Some (case_start cj f m (S h)).
  Proof. intros Hlen Hnd HL. apply lookup_union_Some_l. by apply case_binds_new. Qed.

  (** [M''] agrees with [M] off [Lfs]. *)
  Theorem case_agree (M : MEnv) : MAgreeOff (λ a, a ∈ Lfs) M (binds ∪ M).
  Proof.
    intros l Hl. apply lookup_union_r. destruct (binds !! l) as [c|] eqn:E; [|done]. exfalso.
    destruct (case_binds_cases l c E) as (h & L & HL & -> & _). apply Hl. simpl. by eapply elem_of_list_lookup_2.
  Qed.

  (** [M] is kept: the new keys' atoms are fresh for it. *)
  Lemma case_map_old (M : MEnv) l c :
    (∀ a, a ∈ Lfs → NAtom a ∉ menv_names M) → M !! l = Some c → (binds ∪ M) !! l = Some c.
  Proof.
    intros HM Hl. rewrite (case_agree M l); [done|]. intros Ha. by apply (menv_fresh_keys M (loc_atom l) (HM _ Ha) l c Hl).
  Qed.
End map.

Section case.
  Context {DD : Decls} {Θ : Theta}.

  Local Notation mapc Lfs ρs K m n cj f M :=
    (list_to_map (case_binds Lfs (case_poss ρs K m n) (case_starts cj f m n)) ∪ M : MEnv) (only parsing).

  (** ** Resolutions *)

  (** Every resolution on an atom outside [Lfs] is [M]'s. *)
  Theorem case_mres_old M Lfs ρs K m n cj f l c0 :
    loc_atom l ∉ Lfs → MRes DD Θ (mapc Lfs ρs K m n cj f M) l c0 ↔ MRes DD Θ M l c0.
  Proof. intros Hl. exact (MRes_off _ _ _ (case_agree Lfs ρs K m n cj f M) l Hl c0). Qed.

  (** A resolution on the new atom at index [h]: the projection of the starting
      cursor along a path of the field's type, below the key's position. *)
  Theorem case_mres_new M Lfs ρs K m n cj f h Lf τh q c0 :
    length Lfs = n → NoDup Lfs → (∀ a, a ∈ Lfs → NAtom a ∉ menv_names M) → Lfs !! h = Some Lf →
    TyAt DD Θ (case_pos ρs K m (S h)) τh →
    MRes DD Θ (mapc Lfs ρs K m n cj f M) (MkLoc Lf q) c0 ↔
    ∃ π, q = pos_extend (case_pos ρs K m (S h)) π ∧ PathOf DD τh π ∧ proj (case_start cj f m (S h)) π = Some c0.
  Proof.
    intros Hlen Hnd HM HL [τR [HR Ht]]. split.
    - intros (π0 & π1 & τR' & τ0 & d & Hk & Hp & HΘ & Ht' & Hpo & Hc). simpl in *.
      destruct (case_map_cases Lfs ρs K m n cj f M _ d Hk) as [Ho|(h' & L' & HL' & Heq & ->)].
      + exfalso. by apply (menv_fresh_keys M Lf (HM Lf ltac:(by eapply elem_of_list_lookup_2)) _ d Ho).
      + injection Heq as <- Hq. assert (h' = h) as -> by (by eapply NoDup_lookup).
        pose proof (f_equal pos_region Hq) as Hr. pose proof (f_equal pos_path Hq) as Hπ. simpl in Hr, Hπ.
        rewrite Hr, HR in HΘ. injection HΘ as <-. rewrite Hπ in Ht'.
        rewrite (TypeAt_functional _ _ _ _ Ht' Ht) in Hpo. exists π1. split_and!; [|done|done].
        destruct q as [qr qp]. unfold pos_extend. simpl in *. by rewrite <-Hr, <-Hπ, Hp.
    - intros (π & -> & Hpo & Hc). exists (pos_path (case_pos ρs K m (S h))), π, τR, τh, (case_start cj f m (S h)).
      split_and!; [|done|exact HR|exact Ht|exact Hpo|exact Hc].
      change (pos_region (loc_pos (MkLoc Lf (pos_extend (case_pos ρs K m (S h)) π)))) with
        (pos_region (case_pos ρs K m (S h))).
      change (loc_atom (MkLoc Lf (pos_extend (case_pos ρs K m (S h)) π))) with Lf.
      rewrite case_pos_eta. by apply case_map_new.
  Qed.

  (** The new key resolves to its starting cursor. *)
  Theorem case_mres_start M Lfs ρs K m n cj f h Lf τh :
    length Lfs = n → NoDup Lfs → (∀ a, a ∈ Lfs → NAtom a ∉ menv_names M) → Lfs !! h = Some Lf →
    TyAt DD Θ (case_pos ρs K m (S h)) τh →
    MRes DD Θ (mapc Lfs ρs K m n cj f M) (MkLoc Lf (case_pos ρs K m (S h))) (case_start cj f m (S h)).
  Proof.
    intros Hlen Hnd HM HL HT. apply (case_mres_new M Lfs ρs K m n cj f h Lf τh); [done..|].
    exists []. split_and!; [by rewrite pos_extend_nil|apply PathOf_nil|done].
  Qed.

  (** A resolution at [M''] is [M]'s or stands in the scrutinee's region. *)
  Lemma case_mres_cases M Lfs ρs K m n cj f l c0 :
    MRes DD Θ (mapc Lfs ρs K m n cj f M) l c0 → MRes DD Θ M l c0 ∨ pos_region (loc_pos l) = pos_region ρs.
  Proof.
    intros (π0 & π1 & τR & τ0 & d & Hk & Hrest).
    destruct (case_map_cases Lfs ρs K m n cj f M _ d Hk) as [Ho|(h & L & _ & Heq & _)].
    - left. by exists π0, π1, τR, τ0, d.
    - right. pose proof (f_equal (λ x, pos_region (loc_pos x)) Heq) as Hr. simpl in Hr. by rewrite Hr, case_pos_region.
  Qed.

  (** ** One datatype *)

  (** The scrutinee stands at the step's own datatype. *)
  Theorem case_scrutinee_tyat Σ S M ls i CF K τ τs :
    WfDecl DD → MWF DD Θ M → Complete DD Θ S M Σ → ls ∈ Σ →
    MRes DD Θ M ls (CMk i CF) → TagAt S (loc_pos ls) i K → InCtors DD τ K τs →
    TyAt DD Θ (loc_pos ls) τ.
  Proof.
    intros Hwf HMwf Hcomp Hls Hres Htag Hctor. destruct (Hcomp ls Hls) as (c & Hm & τ2 & c' & Ht & Hv).
    rewrite (MRes_functional _ _ _ _ (proj2 HMwf) Hm Hres) in Hv.
    destruct (vwf_inv_data _ _ _ _ _ Hv) as (K2 & τs2 & _ & _ & _ & Htag2 & Hc & _). simpl in Htag2.
    rewrite (TagAt_functional _ _ _ _ _ Htag2 Htag) in Hc.
    by destruct (InCtors_unique _ _ _ _ _ (wf_names_unique _ Hwf) Hc Hctor) as [<- _].
  Qed.

  (** At T-Concrete-Loc's type: the step's [τ] and [τs] are the typed ones. *)
  Theorem case_facts Σ S M ls i CF K τ τs τ'' :
    WfDecl DD → MWF DD Θ M → Complete DD Θ S M Σ → ls ∈ Σ → TyAt DD Θ (loc_pos ls) τ'' →
    MRes DD Θ M ls (CMk i CF) → TagAt S (loc_pos ls) i K → InCtors DD τ K τs →
    τ'' = τ ∧ ∀ τ2 τs2, InCtors DD τ2 K τs2 → τ2 = τ ∧ τs2 = τs.
  Proof.
    intros Hwf HMwf Hcomp Hls HT Hres Htag Hctor. split.
    - exact (TyAt_functional _ _ _ HT (case_scrutinee_tyat Σ S M ls i CF K τ τs Hwf HMwf Hcomp Hls Hres Htag Hctor)).
    - intros τ2 τs2 H2. exact (InCtors_unique _ _ _ _ _ (wf_names_unique _ Hwf) H2 Hctor).
  Qed.

  (** ** The field types and the starting traversals *)

  Lemma case_self_field τ K τs m h τh :
    WfDecl DD → InCtors DD τ K τs → m = num_factored τs τ → τs !! h = Some τh → ¬ h < m → τh = τ.
  Proof.
    intros Hwf Hc -> Hh Hge. destruct (decide (τh = τ)) as [|Hne]; [done|]. exfalso.
    by apply Hge, (proj2 (num_factored_spec τ K τs h τh Hwf Hc Hh)).
  Qed.

  (** Binder [h]'s position has the field's type. *)
  Theorem case_tyat St ρs K τ τs n m g f τf cj h τh :
    WfDecl DD → CaseCursors DD St ρs K τ τs n m g f τf cj → TyAt DD Θ ρs τ → τs !! h = Some τh →
    TyAt DD Θ (case_pos ρs K m (S h)) τh.
  Proof.
    intros Hwf [Hc Hn Hm _ _ _] HT Hh. unfold case_pos. destruct (decide (S h ≤ m)) as [Hle|Hgt].
    - assert (Hh1 : τs !! (S h - 1) = Some τh) by (by replace (S h - 1) with h by lia).
      apply (field_tyat_child ρs τ K (S h) τh HT).
      + exists τs, τh. simpl. rewrite Nat.sub_0_r. split_and!; [done|lia|done|].
        rewrite Hm in Hle. apply (proj1 (num_factored_spec τ K τs h τh Hwf Hc Hh)). lia.
      + exact (TypeOfField_of_InCtors τ K τs (S h) τh (wf_names_unique _ Hwf) Hc ltac:(lia) Hh1).
    - by rewrite (case_self_field τ K τs m h τh Hwf Hc Hm Hh ltac:(lia)).
  Qed.

  (** Binder [h]'s traversal, from its starting cursor to its end cursor: the
      step's own premise. *)
  Theorem case_start_vwf St ρs K τ τs n m g f τf cj h τh :
    WfDecl DD → CaseCursors DD St ρs K τ τs n m g f τf cj → τs !! h = Some τh →
    VWF DD St (case_pos ρs K m (S h)) (case_start cj f m (S h)) τh (case_end g f m (S h)).
  Proof.
    intros Hwf [Hc Hn Hm Hfield Hfac Hself] Hh. pose proof (lookup_lt_Some _ _ _ Hh) as Hlt.
    unfold case_pos, case_start, case_end. destruct (decide (S h ≤ m)) as [Hle|Hgt].
    - pose proof (Hfield (S h) ltac:(lia) Hle) as E. replace (S h - 1) with h in E by lia. rewrite Hh in E.
      injection E as ->. exact (Hfac (S h) ltac:(lia) Hle).
    - rewrite (case_self_field τ K τs m h τh Hwf Hc Hm Hh ltac:(lia)).
      exact (Hself (S h - m) ltac:(lia) ltac:(lia)).
  Qed.

  (** ** Allocated positions, the write log, formation *)

  (** lem:allocpos-step, item case: a new key's cone lies in the scrutinee's, so
      the scrutinee's own atom resolves there. *)
  Theorem lem_allocpos_step_case M Lfs ls K m n cj f c ρ' :
    MKeysTyped DD Θ M → (∀ a, a ∈ Lfs → NAtom a ∉ menv_names M) → MRes DD Θ M ls c →
    AllocPos DD Θ (mapc Lfs (loc_pos ls) K m n cj f M) ρ' ↔ AllocPos DD Θ M ρ'.
  Proof.
    intros Hty HM Hc. split.
    - intros (Lx & c' & π0 & π1 & τR & τ0 & d & Hk & Hp & HΘ & Ht & Hpo & Hd). simpl in *.
      destruct (case_map_cases Lfs (loc_pos ls) K m n cj f M _ d Hk) as [Ho|(h & L & _ & Heq & _)].
      + by exists Lx, c', π0, π1, τR, τ0, d.
      + destruct (case_pos_below (loc_pos ls) K m (S h)) as [πh Hb]. rewrite Hb in Heq. unfold pos_extend in Heq.
        injection Heq as _ Hr Hπ. subst π0. rewrite Hr in HΘ.
        destruct (TypeAt_app_inv _ _ _ _ Ht) as (τ1 & Ht1 & Ht2).
        assert (HT : TyAt DD Θ (loc_pos ls) τ1) by (by exists τR).
        pose proof (PathOf_app _ _ _ _ Ht2 Hpo) as Hp1.
        destruct (MRes_typed M ls c Hty Hc) as (τR' & τ1' & HΘ' & Ht' & Hcur).
        rewrite HΘ in HΘ'. injection HΘ' as <-. rewrite (TypeAt_functional _ _ _ _ Ht' Ht1) in Hcur.
        destruct (proj2 (proj_defined_iff _ _ (πh ++ π1) Hcur) Hp1) as [c2 Hc2].
        exists (loc_atom ls), c2.
        assert (Hρ : ρ' = pos_extend (loc_pos ls) (πh ++ π1)).
        { destruct ρ' as [r p]. unfold pos_extend. simpl in *. by rewrite <-Hr, Hp, app_assoc. }
        rewrite Hρ. apply (MRes_extend_path M (loc_atom ls) (loc_pos ls) c τ1); [|done|done|done].
        by rewrite case_loc_eta.
    - apply allocpos_mono_map. intros l c0. by apply case_map_old.
  Qed.

  Theorem case_wlog M Lfs ρs K m n cj f S :
    (∀ a, a ∈ Lfs → NAtom a ∉ menv_names M) → WLog (AllocPos DD Θ M) S →
    WLog (AllocPos DD Θ (mapc Lfs ρs K m n cj f M)) S.
  Proof.
    intros HM. apply WLog_mono. intros ρ. apply allocpos_mono_map. intros l c0. by apply case_map_old.
  Qed.

  (** Formation: distinct fresh atoms, each starting cursor a layout cursor of
      its field's type. *)
  Theorem case_mwf M St Lfs ρs K τ τs n m g f τf cj :
    WfDecl DD → MWF DD Θ M → CaseCursors DD St ρs K τ τs n m g f τf cj → TyAt DD Θ ρs τ →
    length Lfs = n → NoDup Lfs → (∀ a, a ∈ Lfs → NAtom a ∉ menv_names M) →
    MWF DD Θ (mapc Lfs ρs K m n cj f M).
  Proof.
    intros Hwf [Hty Hu] Hcs HT Hlen Hnd HM. split.
    - intros l c Hl. destruct (case_map_cases Lfs ρs K m n cj f M _ c Hl) as [Ho|(h & L & HL & -> & ->)]; [by apply Hty|].
      pose proof (lookup_lt_Some _ _ _ HL) as Hh.
      assert (Hn : n = length τs) by (by destruct Hcs).
      destruct (lookup_lt_is_Some_2 τs h) as [τh Hτh]; [lia|].
      destruct (case_tyat St ρs K τ τs n m g f τf cj h τh Hwf Hcs HT Hτh) as (τR & HR & Ht).
      exists τR, τh. split_and!; [exact HR|exact Ht|].
      exact (proj1 (VWF_sorts _ _ _ _ _ (case_start_vwf St ρs K τ τs n m g f τf cj h τh Hwf Hcs Hτh))).
    - intros l1 l2 c1 c2 H1 H2 Ha.
      destruct (case_map_cases Lfs ρs K m n cj f M _ c1 H1) as [O1|(h1 & L1 & HL1 & -> & _)];
        destruct (case_map_cases Lfs ρs K m n cj f M _ c2 H2) as [O2|(h2 & L2 & HL2 & -> & _)]; simpl in Ha.
      + by apply (Hu l1 l2 c1 c2).
      + exfalso. subst L2. eapply (menv_fresh_keys M _ (HM _ ltac:(by eapply elem_of_list_lookup_2)) l1 c1 O1). done.
      + exfalso. subst L1. eapply (menv_fresh_keys M _ (HM _ ltac:(by eapply elem_of_list_lookup_2)) l2 c2 O2). done.
      + subst L2. assert (h1 = h2) as -> by (by eapply NoDup_lookup). done.
  Qed.

  (** ** swf:complete and awf:unstarted at the post-state *)

  (** swf:complete at the new [Σ]: the old members read old atoms, the new ones
      have the step's own traversals. *)
  Theorem case_complete Σ St M Lfs ρs K τ τs n m g f τf cj :
    WfDecl DD → CaseCursors DD St ρs K τ τs n m g f τf cj → TyAt DD Θ ρs τ →
    length Lfs = n → NoDup Lfs → (∀ a, a ∈ Lfs → NAtom a ∉ menv_names M) →
    (∀ a, a ∈ Lfs → NAtom a ∉ locset_names Σ) → Complete DD Θ St M Σ →
    Complete DD Θ St (mapc Lfs ρs K m n cj f M) (Σ ∪ list_to_set (zip_with MkLoc Lfs (case_poss ρs K m n))).
  Proof.
    intros Hwf Hcs HT Hlen Hnd HM HΣ Hcomp l Hl. apply elem_of_union in Hl as [Hl|Hl].
    - destruct (Hcomp l Hl) as (c & Hm & Hrest). exists c. split; [|done].
      apply case_mres_old; [|done]. intros Ha. exact (locset_fresh_atom Σ _ l (HΣ _ Ha) Hl eq_refl).
    - apply elem_of_list_to_set, elem_of_lookup_zip_with in Hl as (h & L & ρ & -> & HL & Hρ).
      apply case_poss_lookup in Hρ as [Hh ->].
      assert (Hn : n = length τs) by (by destruct Hcs).
      destruct (lookup_lt_is_Some_2 τs h) as [τh Hτh]; [lia|].
      pose proof (case_tyat St ρs K τ τs n m g f τf cj h τh Hwf Hcs HT Hτh) as HTh.
      exists (case_start cj f m (S h)). split; [exact (case_mres_start M Lfs ρs K m n cj f h L τh Hlen Hnd HM HL HTh)|].
      exists τh, (case_end g f m (S h)). split; [exact HTh|].
      exact (case_start_vwf St ρs K τ τs n m g f τf cj h τh Hwf Hcs Hτh).
  Qed.

  (** awf:unstarted: the new bindings stand in the scrutinee's region, where the
      input already resolves, so [A] is not [φ] there. *)
  Theorem case_unstarted S M A N Lfs ls K m n cj f τ c :
    TyAt DD Θ (loc_pos ls) τ → MRes DD Θ M ls c → AllocWF DD Θ S M A N →
    ∀ R, A !! R = Some Unstarted →
      ¬ ∃ Lx π c0, PathsReg DD Θ R π ∧ MRes DD Θ (mapc Lfs (loc_pos ls) K m n cj f M) (MkLoc Lx (MkPos R π)) c0.
  Proof.
    intros (τR & HΘ & Ht) Hc [Hun _] R HR (Lx & π & c0 & Hp & Hm).
    destruct (case_mres_cases M Lfs (loc_pos ls) K m n cj f _ c0 Hm) as [Ho|Hr].
    - apply (Hun R HR). by exists Lx, π, c0.
    - simpl in Hr. subst R. apply (Hun _ HR). exists (loc_atom ls), (pos_path (loc_pos ls)), c. split.
      + exists τR. split; [done|]. by eapply TypeAt_PathOf.
      + by rewrite case_pos_eta, case_loc_eta.
  Qed.
End case.

(** ** Store well-formedness off fresh atoms *)

(** A map agreeing with [M] off atoms the five components do not name, with no
    new allocated position and awf:unstarted asked of it directly (the item is
    negative in the map and quantifies over every atom), keeps all fourteen
    clauses. *)
Theorem storewf_off {DD : Decls} {Θ : Theta} (X : Atom → Prop) Σ C A N U M M' S :
  MAgreeOff X M M' →
  (∀ a, X a → NAtom a ∉ locset_names Σ) → (∀ a, X a → NAtom a ∉ cenv_names C) → (∀ a, X a → ¬ AEnvOcc A (NAtom a)) →
  (∀ a, X a → NAtom a ∉ locset_names N) → (∀ a, X a → NAtom a ∉ locset_names U) →
  (∀ ρ, AllocPos DD Θ M' ρ → AllocPos DD Θ M ρ) →
  (∀ R, A !! R = Some Unstarted → ¬ ∃ Lx π c, PathsReg DD Θ R π ∧ MRes DD Θ M' (MkLoc Lx (MkPos R π)) c) →
  StoreWF DD Θ Σ C A N U M S → StoreWF DD Θ Σ C A N U M' S.
Proof.
  intros HMM HΣ HC HA HN HU HAP Hun
    (H1 & H2 & [_ H3] & H4 & H5 & H6 & H7 & (H8a & H8b & H8c) & H9 & H10 & H11 & H12 & H13 & H14).
  assert (nS : ∀ l, l ∈ Σ → ¬ X (loc_atom l)) by (intros l Hl Hx; exact (locset_fresh_atom Σ _ l (HΣ _ Hx) Hl eq_refl)).
  assert (nN : ∀ l, l ∈ N → ¬ X (loc_atom l)) by (intros l Hl Hx; exact (locset_fresh_atom N _ l (HN _ Hx) Hl eq_refl)).
  assert (nU : ∀ l, l ∈ U → ¬ X (loc_atom l)) by (intros l Hl Hx; exact (locset_fresh_atom U _ l (HU _ Hx) Hl eq_refl)).
  assert (nNU : ∀ l, l ∈ N ∪ U → ¬ X (loc_atom l)).
  { intros l Hl. apply elem_of_union in Hl as [Hl|Hl]; [by apply nN|by apply nU]. }
  assert (nA : ∀ R π E, Observe DD Θ A R π (OLoc E) → ¬ X (loc_atom E)).
  { intros R π E HE Hx. exact (aenv_fresh_observe DD Θ A _ R π E (HA _ Hx) HE eq_refl). }
  pose proof (MRes_off (DD := DD) (Θ := Θ) X M M' HMM) as Er.
  unfold StoreWF. split_and!.
  - (* swf:complete *)
    intros l Hl. destruct (H1 l Hl) as (c & Hm & Hrest). exists c. split; [|done]. exact (proj2 (Er l (nS l Hl) c) Hm).
  - (* swf:constraints *)
    intros l le Hl.
    assert (nk : ¬ X (loc_atom l)) by (intros Hx; exact (cenv_fresh_key C _ l le (HC _ Hx) Hl eq_refl)).
    assert (ns : ∀ l', le_source le = Some l' → ¬ X (loc_atom l')).
    { intros l' Hs Hx. exact (cenv_fresh_source C _ l le l' (HC _ Hx) Hl Hs eq_refl). }
    exact (proj2 (Realizes_off X M M' HMM S l le nk ns) (H2 l le Hl)).
  - (* swf:allocation: awf:unstarted asked directly, awf:entry at observed atoms *)
    split; [exact Hun|]. intros R π E HE. destruct (H3 R π E HE) as (c & τ & Hm & Hrest). exists c, τ.
    split; [|done]. exact (proj2 (Er E (nA _ _ _ HE) c) Hm).
  - (* swf:nursery *)
    intros l Hl. destruct (H4 l Hl) as (c & Hm & Hw). exists c. split; [|done]. exact (proj2 (Er l (nN l Hl) c) Hm).
  - (* swf:claims-walk *)
    intros l Hl. destruct (H5 l Hl) as (c & Hm & Hrest). exists c. split; [|done]. exact (proj2 (Er l (nU l Hl) c) Hm).
  - (* swf:claims-cover *)
    intros ρ i Ha Hi. destruct (H6 ρ i (HAP ρ Ha) Hi) as (lu & π' & τ & c & ce & k1 & k2 & Hu & Ht & Hp & Hρ & Hm & He & Hk1 & Hk2 & Hk).
    exists lu, π', τ, c, ce, k1, k2. split_and!; try done; try lia.
    + exact (proj2 (Er lu (nU lu Hu) c) Hm).
    + exact (proj2 (EndOf_off X M M' HMM S lu (nU lu Hu) ce) He).
  - (* swf:claims-disjoint *)
    intros l1 l2 X1 X2 H1' H2' Hne Hr1 Hr2.
    apply (H7 l1 l2); [done|done|done| |].
    + exact (proj1 (MemberReads_off X M M' HMM S l1 (nU l1 H1') X1) Hr1).
    + exact (proj1 (MemberReads_off X M M' HMM S l2 (nU l2 H2') X2) Hr2).
  - (* swf:chains *)
    split_and!; [|exact H8b|exact H8c]. intros x y cx cy Hx Hy Hp Hmx Hmy.
    exact (H8a x y cx cy Hx Hy Hp (proj1 (Er x (nN x Hx) cx) Hmx) (proj1 (Er y (nN y Hy) cy) Hmy)).
  - (* swf:entry-max *)
    intros R π E x cx cE HE Hx Hp Hmx HmE.
    exact (H9 R π E x cx cE HE Hx Hp (proj1 (Er x (nN x Hx) cx) Hmx) (proj1 (Er E (nA _ _ _ HE) cE) HmE)).
  - (* swf:node-order *)
    intros lu c τ c' t t' Hu Hm. exact (H10 lu c τ c' t t' Hu (proj1 (Er lu (nU lu Hu) c) Hm)).
  - (* swf:cursor-cut *)
    intros lx c τ π1 π3 k1 k2 i1 i2 Hlx Hb.
    exact (H11 lx c τ π1 π3 k1 k2 i1 i2 Hlx
      (proj1 (MemBoundary_off X M M' HMM S N N U U lx c (nNU lx Hlx) (iff_refl _) (iff_refl _)) Hb)).
  - (* swf:straddler *)
    exact H12.
  - (* swf:member-front *)
    intros R π E lx HE Hlx Hp Hd.
    assert (EB : ∀ c, MemBoundary DD Θ S M' N U lx c ↔ MemBoundary DD Θ S M N U lx c).
    { intros c. exact (MemBoundary_off X M M' HMM S N N U U lx c (nNU lx Hlx) (iff_refl _) (iff_refl _)). }
    assert (EF : ∀ c, Front DD Θ S M' N E c ↔ Front DD Θ S M N E c).
    { intros c. exact (Front_off X M M' HMM S N N E c (nA _ _ _ HE) (iff_refl _)). }
    destruct (H13 R π E lx HE Hlx Hp (proj1 (MDef_off X M M' HMM lx (nNU lx Hlx)) Hd)) as [(cb & cf & Hb & Hf) Hall].
    split.
    + exists cb, cf. exact (conj (proj2 (EB cb) Hb) (proj2 (EF cf) Hf)).
    + intros cb' cf' τ π' Hb' Hf'. exact (Hall cb' cf' τ π' (proj1 (EB cb') Hb') (proj1 (EF cf') Hf')).
  - (* swf:nursery-cross *)
    intros x y cx cy τ π1 π3 kx1 ky1 kx2 ky2 Hx Hy Hp Hmx Hmy.
    exact (H14 x y cx cy τ π1 π3 kx1 ky1 kx2 ky2 Hx Hy Hp (proj1 (Er x (nN x Hx) cx) Hmx) (proj1 (Er y (nN y Hy) cy) Hmy)).
Qed.

(** ** The fourteen clauses *)

Theorem storewf_case {DD : Decls} {Θ : Theta} Σ C A N U M S ls i CF K τ τs n m g f τf cj Lfs :
  WfDecl DD → MWF DD Θ M → StoreWF DD Θ Σ C A N U M S → ls ∈ Σ →
  MRes DD Θ M ls (CMk i CF) → TagAt S (loc_pos ls) i K → CaseCursors DD S (loc_pos ls) K τ τs n m g f τf cj →
  length Lfs = n → NoDup Lfs →
  (∀ a, a ∈ Lfs → NAtom a ∉ menv_names M) → (∀ a, a ∈ Lfs → NAtom a ∉ locset_names Σ) →
  (∀ a, a ∈ Lfs → NAtom a ∉ cenv_names C) → (∀ a, a ∈ Lfs → ¬ AEnvOcc A (NAtom a)) →
  (∀ a, a ∈ Lfs → NAtom a ∉ locset_names N) → (∀ a, a ∈ Lfs → NAtom a ∉ locset_names U) →
  StoreWF DD Θ (Σ ∪ list_to_set (zip_with MkLoc Lfs (case_poss (loc_pos ls) K m n))) C A N U
    (list_to_map (case_binds Lfs (case_poss (loc_pos ls) K m n) (case_starts cj f m n)) ∪ M) S.
Proof.
  intros Hwf HMwf Hsw Hls Hres Htag Hcs Hlen Hnd HM HΣ HC HA HN HU.
  assert (Hctor : InCtors DD τ K τs) by (by destruct Hcs).
  pose proof (proj1 Hsw) as Hcomp. pose proof (proj1 (proj2 (proj2 Hsw))) as Hawf.
  pose proof (case_scrutinee_tyat Σ S M ls i CF K τ τs Hwf HMwf Hcomp Hls Hres Htag Hctor) as HT.
  pose proof (storewf_off (DD := DD) (Θ := Θ) (λ a, a ∈ Lfs) Σ C A N U M _ S
    (case_agree Lfs (loc_pos ls) K m n cj f M) HΣ HC HA HN HU
    (λ ρ, proj1 (lem_allocpos_step_case M Lfs ls K m n cj f _ ρ (proj1 HMwf) HM Hres))
    (case_unstarted S M A N Lfs ls K m n cj f τ _ HT Hres Hawf) Hsw) as Hoff.
  exact (conj (case_complete Σ S M Lfs (loc_pos ls) K τ τs n m g f τf cj Hwf Hcs HT Hlen Hnd HM HΣ Hcomp) (proj2 Hoff)).
Qed.
