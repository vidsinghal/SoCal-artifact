(** * Properties of the write log

    gr:writelog's two characterizations (the empty log, and [S · w]), prefix
    inheritance, def:storeview's lookup and its functionality under
    condition 2, written indices, stamps, and append-only extension. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Store.

Section store.
  Implicit Types (S T : Store) (a : Addr) (K : Con) (ρ : Pos).

  Lemma elem_of_addrs S a : a ∈ addrs S ↔ ∃ K, (a, K) ∈ S.
  Proof.
    unfold addrs. rewrite elem_of_list_fmap. split.
    - intros ([a' K] & -> & Hin). by exists K.
    - intros (K & Hin). by exists (a, K).
  Qed.

  Lemma addrs_app S T : addrs (S ++ T) = addrs S ++ addrs T.
  Proof. apply fmap_app. Qed.

  Lemma addrs_snoc S a K : addrs (snoc S a K) = addrs S ++ [a].
  Proof. unfold snoc. by rewrite addrs_app. Qed.

  (** gr:writelog-addrs: [addrs(ε) = ∅], [addrs(S · (ρ[i], K)) = addrs(S) ∪ {ρ[i]}]. *)
  Lemma elem_of_addrs_snoc S a K b : b ∈ addrs (snoc S a K) ↔ b ∈ addrs S ∨ b = a.
  Proof. rewrite addrs_snoc, elem_of_app, elem_of_list_singleton. done. Qed.

  Lemma addrs_set_spec S a : a ∈ addrs_set S ↔ a ∈ addrs S.
  Proof. unfold addrs_set. by rewrite elem_of_list_to_set. Qed.

  (** ** Formation *)

  Lemma WriteOnce_nil : WriteOnce [].
  Proof. constructor. Qed.

  Lemma WriteOnce_snoc S a K : WriteOnce (snoc S a K) ↔ WriteOnce S ∧ a ∉ addrs S.
  Proof.
    unfold WriteOnce. rewrite addrs_snoc, NoDup_app. split.
    - intros (Hnd & Hdis & _). split; [done|]. intros Hin. by apply (Hdis a Hin), elem_of_list_singleton.
    - intros [Hnd Hn]. split_and!; [done| |apply NoDup_singleton].
      intros x Hx Hxa%elem_of_list_singleton. by subst.
  Qed.

  Lemma WriteOnce_app_l S T : WriteOnce (S ++ T) → WriteOnce S.
  Proof. unfold WriteOnce. rewrite addrs_app, NoDup_app. by intros []. Qed.

  (** [ε : WLog(W)] for every [W]. *)
  Lemma WLog_nil W : WLog W [].
  Proof. split; [by intros ? ?%not_elem_of_nil|apply WriteOnce_nil]. Qed.

  (** [S · (ρ[i], K) : WLog(W)] iff [S : WLog(W)], [ρ ∈ W] and
      [ρ[i] ∉ addrs(S)]. *)
  Lemma WLog_snoc W S a K : WLog W (snoc S a K) ↔ WLog W S ∧ W (addr_pos a) ∧ a ∉ addrs S.
  Proof.
    unfold WLog. rewrite WriteOnce_snoc. unfold snoc. split.
    - intros [Hpos [Hwo Hn]]. split_and!; [|done|by apply (Hpos (a, K)), elem_of_app; right; left|done].
      intros e He. apply Hpos, elem_of_app. by left.
    - intros [[Hpos Hwo] [Hw Hn]]. split; [|done].
      intros e [He|He%elem_of_list_singleton]%elem_of_app; [by apply Hpos|by subst].
  Qed.

  (** Both conditions pass to every prefix. *)
  Lemma WLog_app_l W S T : WLog W (S ++ T) → WLog W S.
  Proof.
    intros [Hpos Hwo]. split; [|by eapply WriteOnce_app_l].
    intros e He. apply Hpos, elem_of_app. by left.
  Qed.

  (** ** The lookup *)

  Lemma Lookup_addrs S ρ i K : Lookup S ρ i K → MkAddr ρ i ∈ addrs S.
  Proof. intros [n Hn]. apply elem_of_addrs. exists K. by eapply elem_of_list_lookup_2. Qed.

  Lemma addrs_Lookup S ρ i : MkAddr ρ i ∈ addrs S → ∃ K, Lookup S ρ i K.
  Proof.
    intros (K & Hin)%elem_of_addrs. apply elem_of_list_lookup in Hin as [n Hn]. by exists K, n.
  Qed.

  (** Under condition 2 the lookup is a partial function of the address,
      and an address has one stamp. *)
  Lemma Stamp_unique S a n1 n2 : WriteOnce S → Stamp S a n1 → Stamp S a n2 → n1 = n2.
  Proof.
    intros Hwo [K1 H1] [K2 H2]. apply (NoDup_lookup (addrs S) n1 n2 a Hwo);
      unfold addrs; by rewrite list_lookup_fmap, ?H1, ?H2.
  Qed.

  Lemma Lookup_functional S ρ i K1 K2 : WriteOnce S → Lookup S ρ i K1 → Lookup S ρ i K2 → K1 = K2.
  Proof.
    intros Hwo [n1 H1] [n2 H2].
    assert (n1 = n2) as <- by (eapply Stamp_unique; [done|by exists K1|by exists K2]).
    congruence.
  Qed.

  Lemma TagAt_functional S ρ i K1 K2 : TagAt S ρ i K1 → TagAt S ρ i K2 → K1 = K2.
  Proof. intros [Hwo H1] [_ H2]. by eapply Lookup_functional. Qed.

  (** ** Written indices and stamps *)

  Lemma written_at_spec S ρ i : i ∈ written_at S ρ ↔ MkAddr ρ i ∈ addrs S.
  Proof.
    unfold written_at. rewrite elem_of_list_to_set, elem_of_list_omap. split.
    - intros (a & Hin & Hs). destruct (decide (addr_pos a = ρ)) as [<-|]; [|done].
      injection Hs as <-. by destruct a.
    - intros Hin. exists (MkAddr ρ i). split; [done|]. simpl. by rewrite decide_True.
  Qed.

  Lemma Stamp_iff_addrs S a : a ∈ addrs S ↔ ∃ n, Stamp S a n.
  Proof.
    rewrite elem_of_addrs. split.
    - intros (K & Hin). apply elem_of_list_lookup in Hin as [n Hn]. by exists n, K.
    - intros (n & K & Hn). exists K. by eapply elem_of_list_lookup_2.
  Qed.

  Lemma Stamp_lt S a n : Stamp S a n → n < length S.
  Proof. intros [K Hn]. by eapply lookup_lt_Some. Qed.

  (** The event appended last has stamp [length S]. *)
  Lemma Stamp_snoc_last S a K : Stamp (snoc S a K) a (length S).
  Proof. exists K. unfold snoc. by rewrite lookup_app_r, Nat.sub_diag by lia. Qed.

  (** ** Append-only extension *)

  Lemma Extends_refl S : Extends S S.
  Proof. exists []. split; [by rewrite app_nil_r|by intros ? ?%not_elem_of_nil]. Qed.

  (** Appending one event at an address [S] leaves unwritten is an
      extension. *)
  Lemma Extends_snoc S a K : a ∉ addrs S → Extends S (snoc S a K).
  Proof. intros Hn. exists [(a, K)]. split; [done|]. by intros e He%elem_of_list_singleton; subst. Qed.

  Lemma Extends_prefix S S' : Extends S S' → ∃ T, S' = S ++ T.
  Proof. intros (T & -> & _). by exists T. Qed.

  (** Condition 2 of the extension passes to the original store. *)
  Lemma Extends_WriteOnce S S' : Extends S S' → WriteOnce S' → WriteOnce S.
  Proof. intros (T & -> & _). apply WriteOnce_app_l. Qed.

  (** Old reads are kept: every event of [S] stands where it was. *)
  Lemma Extends_Lookup S S' ρ i K : Extends S S' → Lookup S ρ i K → Lookup S' ρ i K.
  Proof.
    intros (T & -> & _) [n Hn]. exists n. rewrite lookup_app_l; [done|]. by eapply lookup_lt_Some.
  Qed.

  Lemma Extends_Stamp S S' a n : Extends S S' → Stamp S a n → Stamp S' a n.
  Proof.
    intros (T & -> & _) [K Hn]. exists K. rewrite lookup_app_l; [done|]. by eapply lookup_lt_Some.
  Qed.

  Lemma Extends_TagAt S S' ρ i K : Extends S S' → WriteOnce S' → TagAt S ρ i K → TagAt S' ρ i K.
  Proof. intros Hext Hwo [_ Hl]. split; [done|]. by eapply Extends_Lookup. Qed.

  (** At an address [S] has written, [S'] answers what [S] answers, and
      nothing else. *)
  Lemma Extends_Lookup_old S S' ρ i K :
    Extends S S' → WriteOnce S' → MkAddr ρ i ∈ addrs S → Lookup S' ρ i K → Lookup S ρ i K.
  Proof.
    intros Hext Hwo Hin Hl'. destruct (addrs_Lookup _ _ _ Hin) as [K0 Hl0].
    by rewrite (Lookup_functional S' ρ i K K0 Hwo Hl' (Extends_Lookup _ _ _ _ _ Hext Hl0)).
  Qed.

  Lemma Extends_addrs S S' a : Extends S S' → a ∈ addrs S → a ∈ addrs S'.
  Proof. intros (T & -> & _). rewrite addrs_app, elem_of_app. by left. Qed.

  Lemma Extends_trans S1 S2 S3 : Extends S1 S2 → Extends S2 S3 → Extends S1 S3.
  Proof.
    intros (T1 & -> & H1) (T2 & -> & H2). exists (T1 ++ T2). split; [by rewrite app_assoc|].
    intros e [He|He]%elem_of_app; [by apply H1|]. intros Hin. apply (H2 e He).
    rewrite addrs_app, elem_of_app. by left.
  Qed.

  (** ** The finite-map view, derived *)

  (** At a write-once store the map view holds exactly the store's events. *)
  Lemma store_map_spec S a K : WriteOnce S → store_map S !! a = Some K ↔ (a, K) ∈ S.
  Proof. intros Hwo. unfold store_map. by rewrite <-elem_of_list_to_map. Qed.

  Lemma store_map_Lookup S ρ i K : WriteOnce S → store_map S !! MkAddr ρ i = Some K ↔ Lookup S ρ i K.
  Proof.
    intros Hwo. rewrite store_map_spec by done. unfold Lookup. by rewrite elem_of_list_lookup.
  Qed.

  (** ** [Cells] and [MaxIdx] *)

  Lemma cells_snoc S a K : cells (snoc S a K) = 1 + cells S.
  Proof. unfold cells, snoc. rewrite length_app. simpl. lia. Qed.

  (** An event's stamp is below [Cells(S)], and the appended event's stamp is
      the old [Cells(S)]. *)
  Lemma Stamp_lt_cells S a n : Stamp S a n → n < cells S.
  Proof. apply Stamp_lt. Qed.

  Lemma max_idx_nil ρ : max_idx [] ρ = (-1)%Z.
  Proof. done. Qed.

  Lemma max_idx_cons e S ρ :
    max_idx (e :: S) ρ =
      if decide (addr_pos e.1 = ρ) then Z.max (Z.of_nat (addr_idx e.1)) (max_idx S ρ) else max_idx S ρ.
  Proof. done. Qed.

  Lemma max_idx_ge S ρ : (-1 ≤ max_idx S ρ)%Z.
  Proof. induction S as [|e S IH]; simpl; [lia|]. case_decide; lia. Qed.

  Lemma max_idx_app S T ρ : max_idx (S ++ T) ρ = Z.max (max_idx S ρ) (max_idx T ρ).
  Proof.
    induction S as [|e S IH]; simpl.
    - pose proof (max_idx_ge T ρ). lia.
    - rewrite IH. case_decide; lia.
  Qed.

  (** Appending an event at [ρ[i]] raises [MaxIdx(ρ)] to at least [i] ... *)
  Lemma max_idx_snoc_same S ρ i K :
    max_idx (snoc S (MkAddr ρ i) K) ρ = Z.max (max_idx S ρ) (Z.of_nat i).
  Proof.
    unfold snoc. rewrite max_idx_app. simpl. rewrite decide_True by done. lia.
  Qed.

  (** ... and leaves every other position's [MaxIdx] alone. *)
  Lemma max_idx_snoc_other S a K ρ : addr_pos a ≠ ρ → max_idx (snoc S a K) ρ = max_idx S ρ.
  Proof.
    intros Hne. unfold snoc. rewrite max_idx_app. simpl. rewrite decide_False by done.
    pose proof (max_idx_ge S ρ). lia.
  Qed.

  (** The defining equation [MaxIdx(ρ, S) = max({-1} ∪ dom(S(ρ)))], in
      three parts: every written index is at most [MaxIdx]; [MaxIdx] is [-1]
      exactly when nothing is written at [ρ]; otherwise it is a written
      index. *)
  Lemma max_idx_upper S ρ i : i ∈ written_at S ρ → (Z.of_nat i ≤ max_idx S ρ)%Z.
  Proof.
    rewrite written_at_spec, elem_of_addrs. intros (K & Hin).
    induction S as [|e S IH]; [by apply not_elem_of_nil in Hin|]. simpl.
    apply elem_of_cons in Hin as [<-|Hin]; simpl.
    - rewrite decide_True by done. simpl. lia.
    - specialize (IH Hin). case_decide; lia.
  Qed.

  Lemma max_idx_attained S ρ :
    max_idx S ρ = (-1)%Z ∨ ∃ i, i ∈ written_at S ρ ∧ max_idx S ρ = Z.of_nat i.
  Proof.
    induction S as [|[a K] S IH]; simpl; [by left|].
    case_decide as Hρ; [|destruct IH as [->|(i & Hi & ->)]; [by left|right; exists i]].
    - right. destruct IH as [Hm|(i & Hi & Hm)].
      + exists (addr_idx a). split; [|lia].
        apply written_at_spec, elem_of_addrs. exists K. destruct a as [ρa ia]; simpl in *; subst. left.
      + destruct (Z.max_spec (Z.of_nat (addr_idx a)) (max_idx S ρ)) as [[_ ->]|[_ ->]].
        * exists i. split; [|done]. apply written_at_spec. apply written_at_spec in Hi.
          unfold addrs in *. simpl. rewrite elem_of_cons. by right.
        * exists (addr_idx a). split; [|done].
          apply written_at_spec, elem_of_addrs. exists K. destruct a as [ρa ia]; simpl in *; subst. left.
    - split; [|done]. apply written_at_spec. apply written_at_spec in Hi. unfold addrs in *. simpl. rewrite elem_of_cons. by right.
  Qed.

  Lemma max_idx_empty_iff S ρ : written_at S ρ = ∅ ↔ max_idx S ρ = (-1)%Z.
  Proof.
    split.
    - intros He. destruct (max_idx_attained S ρ) as [?|(i & Hi & _)]; [done|]. set_solver.
    - intros Hm. apply set_eq. intros i. split; [|set_solver].
      intros Hi%max_idx_upper. lia.
  Qed.
End store.
