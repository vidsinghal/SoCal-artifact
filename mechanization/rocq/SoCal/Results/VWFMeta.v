(** * Traversal metatheory: inversion, forward motion, intervals, decomposition

    lem:vwf-inv, lem:vwf-forward, lem:vwf-interval and lem:vwf-decomp of
    [socal-design.tex] (appendix "Inversion and Value Well-Formedness").

    - **The cursor order** [CurLe c c']: the two cursors have the same
      projection domain and [c'] stands at or above [c] at every path where
      both are defined. It is shape-free: no type is read. A traversal
      moves forward in it ([vwf_curle]), strictly at the root index.
    - **Supporting results** read the judgment [VWF] or a valid tree:
      [vwf_curle], [vwf_written] (no write-once hypothesis is needed: a tag
      read already carries one), [vwf_inv_data], [node_view] (the actual
      rule-instance data and ordered children of a valid node),
      [vwf_decomp_tree].
    - **Source-facing statements**, with the source's hypotheses:
      [lem_vwf_inv], [lem_vwf_forward], [lem_vwf_interval], [lem_vwf_decomp]
      ([lem_vwf_decomp_valid] adds the witness's own validity).
    - **Occurrences.** A node occurrence of a tree is an address, the list
      of child indices from the root ([occ]); children keep their rule
      order (the [m] factored premises, then the [p] self-recursive ones).
      Decomposition's witness is an occurrence of the given derivation, not
      merely some derivable judgment, and nothing says it is the only one.
*)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store
  Traversal Results.Traversal.

(** ** The cursor order *)

Definition CurLe (c c' : cursor) : Prop :=
  ∀ π, (is_Some (proj c π) ↔ is_Some (proj c' π)) ∧
       ∀ i i', root_at c π = Some i → root_at c' π = Some i' → i ≤ i'.

Lemma root_at_is_Some c π : is_Some (root_at c π) ↔ is_Some (proj c π).
Proof. unfold root_at. apply fmap_is_Some. Qed.

Lemma root_at_proj c1 c2 π1 π2 : proj c1 π1 = proj c2 π2 → root_at c1 π1 = root_at c2 π2.
Proof. unfold root_at. by intros ->. Qed.

Lemma CurLe_refl c : CurLe c c.
Proof. intros π. split; [done|]. intros i i' H1 H2. rewrite H1 in H2. injection H2. lia. Qed.

Lemma CurLe_trans c1 c2 c3 : CurLe c1 c2 → CurLe c2 c3 → CurLe c1 c3.
Proof.
  intros H12 H23 π. destruct (H12 π) as [D12 L12], (H23 π) as [D23 L23].
  split; [by rewrite D12|]. intros i i3 H1 H3.
  assert (Hs : is_Some (root_at c2 π)).
  { apply root_at_is_Some, D12, root_at_is_Some. by eexists. }
  destruct Hs as [i2 H2]. specialize (L12 _ _ H1 H2). specialize (L23 _ _ H2 H3). lia.
Qed.

(** The root index is the empty path's. *)
Lemma CurLe_root c c' : CurLe c c' → cur_idx c ≤ cur_idx c'.
Proof. intros H. by apply (proj2 (H [])). Qed.

(** At a path [c] defines, so does [c'], at or above. *)
Lemma CurLe_at c c' π i : CurLe c c' → root_at c π = Some i → ∃ i', root_at c' π = Some i' ∧ i ≤ i'.
Proof.
  intros H Hi. destruct (H π) as [D L].
  assert (Hs : is_Some (root_at c' π)) by (apply root_at_is_Some, D, root_at_is_Some; by eexists).
  destruct Hs as [i' Hi']. exists i'. split; [done|]. by apply L.
Qed.

(** [tagNext] moves forward and leaves every non-empty path alone. *)
Lemma proj_tag_next_cons c κ π : proj (tag_next c) (κ :: π) = proj c (κ :: π).
Proof. done. Qed.

Lemma CurLe_tag_next c : CurLe c (tag_next c).
Proof.
  intros [|κ π].
  - split; [split; intros; by eexists|]. intros i i' [= <-] [= <-]. simpl. lia.
  - pose proof (root_at_proj _ _ _ _ (proj_tag_next_cons c κ π)) as E. rewrite proj_tag_next_cons, E.
    apply CurLe_refl.
Qed.

(** Replacing an entry by a cursor that stands forward of it moves the
    whole cursor forward; the other keys are untouched. *)
Lemma proj_replace_eq c κ g π : proj (replace c κ g) (κ :: π) = proj g π.
Proof. by rewrite proj_cons, replace_lookup_eq. Qed.

Lemma proj_replace_ne c κ κ' g π : κ' ≠ κ → proj (replace c κ g) (κ' :: π) = proj c (κ' :: π).
Proof. intros. by rewrite !proj_cons, replace_lookup_ne. Qed.

Lemma CurLe_replace c κ cj g : cur_sub c !! κ = Some cj → CurLe cj g → CurLe c (replace c κ g).
Proof.
  intros Hc Hg [|κ' π].
  - split; [split; intros; by eexists|]. intros i i' [= <-] [= <-]. simpl. lia.
  - destruct (decide (κ' = κ)) as [->|Hne].
    + assert (E : proj c (κ :: π) = proj cj π) by (by rewrite proj_cons, Hc).
      pose proof (root_at_proj _ _ _ _ E) as E'. pose proof (root_at_proj _ _ _ _ (proj_replace_eq c κ g π)) as E''.
      rewrite E, E', proj_replace_eq, E''. apply Hg.
    + pose proof (root_at_proj _ _ _ _ (proj_replace_ne c κ κ' g π Hne)) as E.
      rewrite proj_replace_ne, E by done. apply CurLe_refl.
Qed.

(** ** Path domains *)

Section domains.
  Context {DD : Decls}.

  (** A cursor inhabiting the layouts of two types does not make the types
      equal, but it does give them the same paths: a cursor of [τ] is
      defined exactly at the paths of [τ]. *)
  Lemma IsCursor_paths_iff τ1 τ2 c π :
    IsCursor DD τ1 c → IsCursor DD τ2 c → PathOf DD τ1 π ↔ PathOf DD τ2 π.
  Proof. intros H1 H2. by rewrite <-(proj_defined_iff _ _ _ H1), (proj_defined_iff _ _ _ H2). Qed.

  (** Cursors related by [CurLe] have the same paths, read at any types
      they inhabit. *)
  Lemma CurLe_paths_iff τ1 τ2 c1 c2 π :
    CurLe c1 c2 → IsCursor DD τ1 c1 → IsCursor DD τ2 c2 → PathOf DD τ1 π ↔ PathOf DD τ2 π.
  Proof.
    intros Hle H1 H2. rewrite <-(proj_defined_iff _ _ _ H1), <-(proj_defined_iff _ _ _ H2). apply Hle.
  Qed.
End domains.

(** ** The factored-field thread *)

(** Along [d_0, …, d_m], each step replacing the entry at its own key
    [(K, j)]: the root index never moves; a key outside [(K,1) … (K,j)]
    keeps [d_0]'s entry; and each [(K, j')] with [j' ≤ j] holds [g_{j'}].
    In particular [d_{j-1}]'s entry at [(K,j)] is [d_0]'s: every earlier
    entry replaces its own key alone. *)
Lemma thread (d g : nat → cursor) K m :
  (∀ j, 1 ≤ j → j ≤ m → d j = replace (d (j - 1)) (MkKey K j) (g j)) →
  ∀ j, j ≤ m →
    cur_idx (d j) = cur_idx (d 0) ∧
    (∀ κ, (∀ j', 1 ≤ j' → j' ≤ j → κ ≠ MkKey K j') → cur_sub (d j) !! κ = cur_sub (d 0) !! κ) ∧
    (∀ j', 1 ≤ j' → j' ≤ j → cur_sub (d j) !! MkKey K j' = Some (g j')).
Proof.
  intros Hd. induction j as [|j IH]; intros Hj.
  - split_and!; [done|done|]. intros j' ? ?. lia.
  - destruct (IH ltac:(lia)) as (H1 & H2 & H3). pose proof (Hd (S j) ltac:(lia) ltac:(lia)) as E.
    rewrite Nat.sub_succ, Nat.sub_0_r in E. rewrite E. split_and!.
    + by rewrite replace_idx.
    + intros κ Hκ. rewrite replace_lookup_ne by (apply Hκ; lia). apply H2. intros j' ? ?. apply Hκ; lia.
    + intros j' Hj1 Hj2. destruct (decide (j' = S j)) as [->|Hne].
      * apply replace_lookup_eq.
      * rewrite replace_lookup_ne by (intros [= ?]; lia). apply H3; lia.
Qed.

Section traversal.
  Context {DD : Decls}.

  (** A traversal's two cursors are cursors of its datatype. *)
  Lemma VWF_sorts St ρ c τ c' : VWF DD St ρ c τ c' → IsCursor DD τ c ∧ IsCursor DD τ c'.
  Proof. destruct 1. done. Qed.

  (** ** Forward motion, shape-free *)

  Theorem vwf_curle St ρ c τ c' : VWF DD St ρ c τ c' → CurLe c c' ∧ cur_idx c < cur_idx c'.
  Proof.
    induction 1 as [ρ i CF τ K τs n m p d g f τf cj Htag Hctor Hn Hm Hp Hd0 Hτf Hcj _ IHfac
                    Hdstep Hf0 _ IHself Hin Hout].
    assert (Hd : ∀ j, j ≤ m → CurLe (d 0) (d j)).
    { induction j as [|j IHj]; intros Hj; [apply CurLe_refl|].
      pose proof (Hdstep (S j) ltac:(lia) ltac:(lia)) as E. rewrite Nat.sub_succ, Nat.sub_0_r in E.
      pose proof (Hcj (S j) ltac:(lia) ltac:(lia)) as Ec. rewrite Nat.sub_succ, Nat.sub_0_r, proj_single in Ec.
      destruct (IHfac (S j) ltac:(lia) ltac:(lia)) as [Hg _].
      rewrite E. eapply CurLe_trans; [apply IHj; lia|]. by eapply CurLe_replace. }
    destruct (thread d g K m Hdstep m ltac:(lia)) as (Hidm & _ & _).
    assert (Hf : ∀ k, k ≤ p → CurLe (d 0) (f k) ∧ S i ≤ cur_idx (f k)).
    { induction k as [|k IHk]; intros Hk.
      - rewrite Hf0. split; [eapply CurLe_trans; [apply (Hd m); lia|apply CurLe_tag_next]|].
        rewrite tag_next_idx, Hidm, Hd0. simpl. lia.
      - destruct (IHk ltac:(lia)) as [H1 H2]. destruct (IHself (S k) ltac:(lia) ltac:(lia)) as [H3 H4].
        rewrite Nat.sub_succ, Nat.sub_0_r in H3, H4. split; [by eapply CurLe_trans|lia]. }
    destruct (Hf p ltac:(lia)) as [H1 H2]. rewrite Hd0 in H1. split; [done|simpl; lia].
  Qed.

  (** lem:vwf-forward: at every path of [τ] both cursors are defined, the
      end at or above the start; strictly above at [ε]. *)
  Theorem lem_vwf_forward St ρ c τ c' :
    WriteOnce St → VWF DD St ρ c τ c' →
    (∀ π, PathOf DD τ π → ∃ i i', root_at c π = Some i ∧ root_at c' π = Some i' ∧ i ≤ i') ∧
    (∃ i i', root_at c [] = Some i ∧ root_at c' [] = Some i' ∧ i < i').
  Proof.
    intros _ H. destruct (vwf_curle _ _ _ _ _ H) as [Hle Hlt]. destruct (VWF_sorts _ _ _ _ _ H) as [Hc _].
    split.
    - intros π Hπ. destruct (proj2 (proj_defined_iff _ _ _ Hc) Hπ) as [c0 Hc0].
      assert (Hi : root_at c π = Some (cur_idx c0)) by (unfold root_at; by rewrite Hc0).
      destruct (CurLe_at _ _ _ _ Hle Hi) as (i' & Hi' & Hle'). by exists (cur_idx c0), i'.
    - exists (cur_idx c), (cur_idx c'). done.
  Qed.

  (** ** Intervals *)

  Theorem vwf_written St ρ c τ c' :
    VWF DD St ρ c τ c' → ∀ x, cur_idx c ≤ x → x < cur_idx c' → x ∈ written_at St ρ.
  Proof.
    induction 1 as [ρ i CF τ K τs n m p d g f τf cj Htag Hctor Hn Hm Hp Hd0 Hτf Hcj _ IHfac
                    Hdstep Hf0 Hself IHself Hin Hout].
    intros x Hx1 Hx2. simpl in Hx1.
    assert (Hi : i ∈ written_at St ρ).
    { apply written_at_spec. destruct Htag as [_ HL]. by eapply Lookup_addrs. }
    destruct (thread d g K m Hdstep m ltac:(lia)) as (Hidm & _ & _). rewrite Hd0 in Hidm. simpl in Hidm.
    assert (Hf : ∀ k, k ≤ p → S i ≤ cur_idx (f k) ∧ ∀ y, S i ≤ y → y < cur_idx (f k) → y ∈ written_at St ρ).
    { induction k as [|k IHk]; intros Hk.
      - rewrite Hf0, tag_next_idx, Hidm. split; [lia|]. intros y ? ?. lia.
      - destruct (IHk ltac:(lia)) as [H1 H2]. pose proof (Hself (S k) ltac:(lia) ltac:(lia)) as Hs.
        pose proof (IHself (S k) ltac:(lia) ltac:(lia)) as Hw. rewrite Nat.sub_succ, Nat.sub_0_r in Hs, Hw.
        destruct (vwf_curle _ _ _ _ _ Hs) as [_ Hlt]. split; [lia|].
        intros y Hy1 Hy2. destruct (decide (y < cur_idx (f k))); [by apply H2|]. apply Hw; lia. }
    destruct (decide (x = i)) as [->|Hne]; [done|]. apply (proj2 (Hf p ltac:(lia))); lia.
  Qed.

  (** lem:vwf-interval: every index of [[i, e)] is written at [ρ], [i] and
      [e] the root indices of the two cursors. *)
  Theorem lem_vwf_interval St ρ c τ c' :
    WriteOnce St → VWF DD St ρ c τ c' →
    ∀ i e, root_at c [] = Some i → root_at c' [] = Some e → ∀ x, i ≤ x → x < e → x ∈ written_at St ρ.
  Proof.
    intros _ H i e [= <-] [= <-] x Hx1 Hx2. by eapply vwf_written.
  Qed.

  (** ** Inversion *)

  (** The data of the rule instance a derivation of the judgment ends in,
      at its own [c]: the tag [K] read at [c]'s root (written), its field
      vector, the cursor sequences, the factored traversals at [d_{j-1}]'s
      entry at [(K,j)] (which is [c]'s own entry), the self-recursive ones,
      and [c' = f_p]. *)
  Theorem vwf_inv_data St ρ c τ c' :
    VWF DD St ρ c τ c' →
    ∃ K τs (d g f : nat → cursor),
      TagAt St ρ (cur_idx c) K ∧ InCtors DD τ K τs ∧
      d 0 = c ∧
      (∀ j, 1 ≤ j → j ≤ num_factored τs τ →
         ∃ cj τj, cur_sub c !! MkKey K j = Some cj ∧ cur_sub (d (j - 1)) !! MkKey K j = Some cj ∧
           τs !! (j - 1) = Some τj ∧ VWF DD St (pos_child ρ (MkKey K j)) cj τj (g j) ∧
           d j = replace (d (j - 1)) (MkKey K j) (g j)) ∧
      (∀ j, j ≤ num_factored τs τ →
         cur_idx (d j) = cur_idx c ∧
         (∀ κ, (∀ j', 1 ≤ j' → j' ≤ j → κ ≠ MkKey K j') → cur_sub (d j) !! κ = cur_sub c !! κ) ∧
         (∀ j', 1 ≤ j' → j' ≤ j → cur_sub (d j) !! MkKey K j' = Some (g j'))) ∧
      f 0 = tag_next (d (num_factored τs τ)) ∧
      (∀ k, 1 ≤ k → k ≤ length τs - num_factored τs τ → VWF DD St ρ (f (k - 1)) τ (f k)) ∧
      c' = f (length τs - num_factored τs τ).
  Proof.
    destruct 1 as [ρ i CF τ K τs n m p d g f τf cj Htag Hctor Hn Hm Hp Hd0 Hτf Hcj Hfac Hdstep Hf0 Hself Hin Hout].
    subst n m p. exists K, τs, d, g, f. pose proof (thread d g K _ Hdstep) as Ht.
    split_and!; [done|done|done| | |done|done|done].
    - intros j Hj1 Hj2. exists (cj j), (τf j).
      pose proof (Hcj j Hj1 Hj2) as Ec. rewrite proj_single in Ec.
      destruct (Ht (j - 1) ltac:(lia)) as (_ & H2 & _).
      assert (E0 : cur_sub (d (j - 1)) !! MkKey K j = cur_sub (d 0) !! MkKey K j).
      { apply H2. intros j' ? ? [= ?]. lia. }
      rewrite Hd0 in E0. simpl in E0. split_and!; [simpl; by rewrite <-E0|done|by apply Hτf|by apply Hfac|by apply Hdstep].
    - intros j Hj. destruct (Ht j Hj) as (H1 & H2 & H3). rewrite Hd0 in H1, H2. done.
  Qed.

  (** lem:vwf-inv, as the source states it: under [⊢data] and condition 2,
      the tag [S(ρ)(i)] is written; its constructor's field vector is the
      unique one; the vector [CF] has an entry at [(K,j)] for each [j ≤ m],
      read by the [j]-th premise at [d_{j-1}], every earlier entry replacing
      its own key alone; and the rule's premises are derivable at the [d_j]
      and [f_k] it computes. *)
  Theorem lem_vwf_inv St ρ i CF τ c' :
    WfDecl DD → WriteOnce St → VWF DD St ρ (CMk i CF) τ c' →
    i ∈ written_at St ρ ∧
    ∃ K τs (d g f : nat → cursor),
      TagAt St ρ i K ∧ (∀ K', TagAt St ρ i K' → K' = K) ∧
      InCtors DD τ K τs ∧ (∀ τs', InCtors DD τ K τs' → τs' = τs) ∧
      d 0 = CMk i CF ∧
      (∀ j, 1 ≤ j → j ≤ num_factored τs τ →
         ∃ cj τj, CF !! MkKey K j = Some cj ∧ cur_sub (d (j - 1)) !! MkKey K j = Some cj ∧
           τs !! (j - 1) = Some τj ∧ VWF DD St (pos_child ρ (MkKey K j)) cj τj (g j) ∧
           d j = replace (d (j - 1)) (MkKey K j) (g j)) ∧
      (∀ j, j ≤ num_factored τs τ →
         cur_idx (d j) = i ∧
         (∀ κ, (∀ j', 1 ≤ j' → j' ≤ j → κ ≠ MkKey K j') → cur_sub (d j) !! κ = CF !! κ) ∧
         (∀ j', 1 ≤ j' → j' ≤ j → cur_sub (d j) !! MkKey K j' = Some (g j'))) ∧
      f 0 = tag_next (d (num_factored τs τ)) ∧
      (∀ k, 1 ≤ k → k ≤ length τs - num_factored τs τ → VWF DD St ρ (f (k - 1)) τ (f k)) ∧
      c' = f (length τs - num_factored τs τ).
  Proof.
    intros Hwf _ H. destruct (vwf_inv_data _ _ _ _ _ H) as (K & τs & d & g & f & Htag & Hc & Hrest).
    split; [apply written_at_spec; destruct Htag as [_ HL]; by eapply Lookup_addrs|].
    exists K, τs, d, g, f. split_and!; [done| |done| |apply Hrest..].
    - intros K' HK'. by apply (TagAt_functional _ _ _ _ _ HK' Htag).
    - intros τs' Hc'. by destruct (InCtors_unique _ _ _ _ _ (wf_names_unique _ Hwf) Hc' Hc).
  Qed.

  (** ** A valid node, read as the rule *)

  (** The rule-instance data of a valid node, as sequences indexed the way
      the rule writes them, with the ordered children: child [j - 1] is the
      [j]-th factored premise ([1 ≤ j ≤ m]), child [m + k - 1] the [k]-th
      self-recursive one ([1 ≤ k ≤ p]), and there are no others. *)
  Theorem node_view St r kids :
    Valid DD St (VNode r kids) →
    ∃ (d g f : nat → cursor) (τf : nat → Ty) (cj : nat → cursor),
      InstOK DD St r ∧ length kids = vi_m r + vi_p r ∧
      d 0 = vi_in r ∧
      (∀ j, 1 ≤ j → j ≤ vi_m r →
         ∃ t, kids !! (j - 1) = Some t ∧ Valid DD St t ∧
           vconcl t = VJ (pos_child (vi_pos r) (MkKey (vi_con r) j)) (cj j) (τf j) (g j) ∧
           vi_fields r !! (j - 1) = Some (τf j) ∧
           cur_sub (d (j - 1)) !! MkKey (vi_con r) j = Some (cj j) ∧
           d j = replace (d (j - 1)) (MkKey (vi_con r) j) (g j)) ∧
      f 0 = tag_next (d (vi_m r)) ∧
      (∀ k, 1 ≤ k → k ≤ vi_p r →
         ∃ t, kids !! (vi_m r + (k - 1)) = Some t ∧ Valid DD St t ∧
           vconcl t = VJ (vi_pos r) (f (k - 1)) (vi_ty r) (f k)) ∧
      vi_out r = f (vi_p r).
  Proof.
    intros Hv. apply Valid_inv in Hv as (Hok & Hk & Hval).
    set (d := λ j, default (vi_in r) (vi_d r !! j)).
    set (g := λ j, default (vi_in r) (vi_g r !! (j - 1))).
    set (f := λ k, default (CMk 0 ∅) (vi_f r !! k)).
    set (τf := λ j, default (vi_ty r) (vi_fields r !! (j - 1))).
    set (cj := λ j, default (vi_in r) (cur_sub (d (j - 1)) !! MkKey (vi_con r) j)).
    pose proof (io_len_d _ _ _ Hok) as Hld. pose proof (io_len_f _ _ _ Hok) as Hlf.
    exists d, g, f, τf, cj. split_and!.
    - done.
    - apply (kids_length r kids Hk).
    - unfold d. by rewrite (io_d0 _ _ _ Hok).
    - intros j Hj1 Hjm. destruct (kid_fac r kids Hk (j - 1) ltac:(lia)) as (t & Ht & Hp).
      apply fac_premise_Some in Hp as (dj & gj & τj & c & Hd & Hg & Hf & Hc & HJ).
      replace (S (j - 1)) with j in * by lia.
      exists t. split_and!; [done|apply Hval; by eapply elem_of_list_lookup_2| | | |].
      + unfold cj, d, g, τf. rewrite Hd, Hg, Hf. simpl. rewrite Hc. simpl. done.
      + unfold τf. by rewrite Hf.
      + unfold cj, d. rewrite Hd. simpl. by rewrite Hc.
      + pose proof (io_dstep _ _ _ Hok _ _ _ Hd Hg) as Hd'. replace (S (j - 1)) with j in Hd' by lia.
        unfold d at 1. rewrite Hd'. simpl. unfold d, g. rewrite Hd, Hg. done.
    - unfold f, d. destruct (vi_d r !! vi_m r) as [dm|] eqn:Hdm.
      + by rewrite (io_f0 _ _ _ Hok dm Hdm).
      + apply lookup_ge_None in Hdm. lia.
    - intros k Hk1 Hkp. destruct (kid_self r kids Hk (k - 1) ltac:(lia)) as (t & Ht & Hp).
      apply self_premise_Some in Hp as (fk & fk1 & Hf1 & Hf2 & HJ). replace (S (k - 1)) with k in * by lia.
      exists t. split_and!; [done|apply Hval; by eapply elem_of_list_lookup_2|]. unfold f. by rewrite Hf1, Hf2.
    - done.
  Qed.

  (** A valid tree's end stands forward of its start. *)
  Corollary Valid_curle St t :
    Valid DD St t → CurLe (vj_in (vconcl t)) (vj_out (vconcl t)) ∧ cur_idx (vj_in (vconcl t)) < cur_idx (vj_out (vconcl t)).
  Proof. intros Hv. by apply (vwf_curle St (vj_pos (vconcl t)) _ (vj_ty (vconcl t))), VWF_of_tree. Qed.

  (** ** Node occurrences *)

  (** The node at address [a]: follow the child indices from the root. *)
  Fixpoint occ (t : vtree) (a : list nat) : option vtree :=
    match a with
    | [] => Some t
    | i :: a' => vt_kids t !! i ≫= λ k, occ k a'
    end.

  Lemma occ_node r kids i a : occ (VNode r kids) (i :: a) = kids !! i ≫= λ k, occ k a.
  Proof. done. Qed.

  (** An occurrence is a subderivation. *)
  Lemma occ_subtrees t a t' : occ t a = Some t' → t' ∈ subtrees t.
  Proof.
    revert t. induction a as [|i a IH]; intros [r kids] H; simpl in H.
    - injection H as <-. simpl. apply elem_of_cons. by left.
    - destruct (kids !! i) as [k|] eqn:Hk; [|done]. simpl in H. simpl. apply elem_of_cons. right.
      apply elem_of_list_join. exists (subtrees k). split; [by apply IH|].
      apply elem_of_list_In, in_map, elem_of_list_In. by eapply elem_of_list_lookup_2.
  Qed.

  Lemma occ_valid St t a t' : Valid DD St t → occ t a = Some t' → Valid DD St t'.
  Proof. intros Hv H. eapply Valid_subtrees; [exact Hv|]. by eapply occ_subtrees. Qed.

  (** ** Decomposition *)

  (** Case 2 of lem:vwf-decomp at [t]: an occurrence of a node at position
      [ρ.π] and type [typeAt(τ, π)], starting at [c↓π], with
      [c(π) < c'(π)]. *)
  Definition DecUse (t : vtree) (ρ : Pos) (c : cursor) (τ : Ty) (c' : cursor) (π : Path) : Prop :=
    ∃ a t', occ t a = Some t' ∧ vj_pos (vconcl t') = pos_extend ρ π ∧ TypeAt DD τ π (vj_ty (vconcl t')) ∧
      proj c π = Some (vj_in (vconcl t')) ∧
      ∃ i i', root_at c π = Some i ∧ root_at c' π = Some i' ∧ i < i'.

  Theorem vwf_decomp_tree St t :
    WfDecl DD → Valid DD St t →
    ∀ ρ c τ c' π, vconcl t = VJ ρ c τ c' → PathOf DD τ π → proj c' π = proj c π ∨ DecUse t ρ c τ c' π.
  Proof.
    intros Hwf. induction t as [r kids IH] using vtree_ind'. intros Hv ρ c τ c' π Hc Hπ.
    unfold vconcl, vi_concl in Hc. simpl in Hc. injection Hc as <- <- <- <-.
    pose proof Hv as Hv'.
    destruct (node_view _ _ _ Hv') as (d & g & f & τf & cj & Hok & Hlen & Hd0 & Hfac & Hf0 & Hself & Hout).
    set (K := vi_con r). set (m := vi_m r). set (p := vi_p r). fold K m p in Hfac, Hf0, Hself, Hout, Hlen.
    assert (Hdstep : ∀ j, 1 ≤ j → j ≤ m → d j = replace (d (j - 1)) (MkKey K j) (g j)).
    { intros j ? ?. by destruct (Hfac j) as (? & _ & _ & _ & _ & _ & ?). }
    pose proof (thread d g K m Hdstep) as Ht.
    (* forward motion along the two sequences *)
    assert (Hdd : ∀ j, j ≤ m → CurLe (d j) (d m)).
    { assert (H : ∀ j j', j ≤ j' → j' ≤ m → CurLe (d j) (d j')).
      { intros j j' Hjj'. induction Hjj' as [|j' Hjj' IHj]; intros Hj'; [apply CurLe_refl|].
        eapply CurLe_trans; [apply IHj; lia|].
        destruct (Hfac (S j') ltac:(lia) ltac:(lia)) as (t & _ & Hvt & HJ & _ & Hcj & E).
        rewrite Nat.sub_succ, Nat.sub_0_r in Hcj, E. rewrite E. eapply CurLe_replace; [exact Hcj|].
        pose proof (proj1 (Valid_curle _ _ Hvt)) as Hle. by rewrite HJ in Hle. }
      intros j Hj. by apply H. }
    assert (Hff : ∀ k, k ≤ p → CurLe (f k) (f p)).
    { assert (H : ∀ k k', k ≤ k' → k' ≤ p → CurLe (f k) (f k')).
      { intros k k' Hkk'. induction Hkk' as [|k' Hkk' IHk]; intros Hk'; [apply CurLe_refl|].
        eapply CurLe_trans; [apply IHk; lia|].
        destruct (Hself (S k') ltac:(lia) ltac:(lia)) as (t & _ & Hvt & HJ).
        rewrite Nat.sub_succ, Nat.sub_0_r in HJ.
        pose proof (proj1 (Valid_curle _ _ Hvt)) as Hle. by rewrite HJ in Hle. }
      intros k Hk. by apply H. }
    assert (Hdc : ∀ j, j ≤ m → CurLe (d j) (vi_out r)).
    { intros j Hj. rewrite Hout. eapply CurLe_trans; [by apply Hdd|].
      eapply CurLe_trans; [apply CurLe_tag_next|]. rewrite <-Hf0. apply Hff. lia. }
    assert (Hfc : ∀ k, k ≤ p → CurLe (f k) (vi_out r)) by (intros k Hk; rewrite Hout; by apply Hff).
    destruct π as [|κ π''].
    { (* A: the empty path; the root itself is the witness *)
      right. exists [], (VNode r kids). split_and!; [done|by rewrite pos_extend_nil|constructor|done|].
      exists (cur_idx (vi_in r)), (cur_idx (vi_out r)). split_and!; [done|done|].
      by destruct (Valid_curle _ _ Hv) as [_ ?]. }
    (* B: a non-empty path [κ.π''] *)
    pose proof Hπ as Hπ'. apply PathOf_cons_inv in Hπ' as (Hinfac & τj & Htof & Hπ'').
    (* B1: the factored-field replacements *)
    assert (HB1 : proj (d m) (κ :: π'') = proj (vi_in r) (κ :: π'') ∨
                  DecUse (VNode r kids) (vi_pos r) (vi_in r) (vi_ty r) (vi_out r) (κ :: π'')).
    { destruct κ as [K' j0]. destruct (decide (K' = K ∧ 1 ≤ j0 ∧ j0 ≤ m)) as [(-> & Hj1 & Hj2)|Hno].
      - destruct (Hfac j0 Hj1 Hj2) as (t & Hkt & Hvt & HJ & Hτf & Hcj & E).
        (* the premise reads [c]'s own entry at [(K, j0)] *)
        destruct (Ht (j0 - 1) ltac:(lia)) as (_ & Hkeep & _).
        assert (Hc0 : cur_sub (vi_in r) !! MkKey K j0 = Some (cj j0)).
        { rewrite <-Hd0, <-Hkeep; [done|]. intros j' ? ? [= ?]. lia. }
        (* its type is the field's, by name uniqueness *)
        assert (Hτ : τj = τf j0).
        { apply (TypeOfField_functional (DD := DD) K j0); [done|].
          apply (TypeOfField_of_InCtors (DD := DD) (vi_ty r) K (vi_fields r)); [apply Hwf|apply Hok|done|done]. }
        subst τj.
        assert (Ein : proj (vi_in r) (MkKey K j0 :: π'') = proj (cj j0) π'') by (by rewrite proj_cons, Hc0).
        destruct (Ht m ltac:(lia)) as (_ & _ & Hset).
        assert (Edm : proj (d m) (MkKey K j0 :: π'') = proj (g j0) π'').
        { rewrite proj_cons, (Hset j0) by lia. done. }
        assert (Edj : proj (d j0) (MkKey K j0 :: π'') = proj (g j0) π'') by (by rewrite E, proj_replace_eq).
        pose proof (Forall_lookup_1 _ _ _ _ IH Hkt) as IHt.
        destruct (IHt Hvt _ _ _ _ π'' HJ Hπ'') as [E1|(a & t' & Ho & Hpos & Hty & Hst & i & i' & Hi & Hi' & Hlt)].
        + left. by rewrite Edm, E1, Ein.
        + right. exists ((j0 - 1) :: a), t'. split_and!.
          * by rewrite occ_node, Hkt.
          * rewrite Hpos. unfold pos_child. by rewrite pos_extend_app.
          * econstructor; [done|exact Htof|done].
          * by rewrite Ein.
          * assert (Hi0 : root_at (vi_in r) (MkKey K j0 :: π'') = Some i) by (by rewrite (root_at_proj _ _ _ _ Ein)).
            assert (Hj : root_at (d j0) (MkKey K j0 :: π'') = Some i') by (by rewrite (root_at_proj _ _ _ _ Edj)).
            destruct (CurLe_at _ _ _ _ (Hdc j0 Hj2) Hj) as (i'' & Hi'' & Hle).
            exists i, i''. split_and!; [done|done|lia].
      - left. destruct (Ht m ltac:(lia)) as (_ & Hkeep & _).
        rewrite !proj_cons, Hkeep, Hd0; [done|]. intros j' Hj1 Hj2 [= -> ->]. apply Hno. done. }
    destruct HB1 as [Edm|Hdu]; [|by right].
    (* B2: the tag advance leaves a non-empty path alone *)
    assert (Ef0 : proj (f 0) (κ :: π'') = proj (vi_in r) (κ :: π'')) by (by rewrite Hf0, proj_tag_next_cons).
    (* B3: the self-recursive traversals, the first change starting at [c↓π] *)
    assert (HB3 : ∀ k, k ≤ p → proj (f k) (κ :: π'') = proj (vi_in r) (κ :: π'') ∨
                  DecUse (VNode r kids) (vi_pos r) (vi_in r) (vi_ty r) (vi_out r) (κ :: π'')).
    { induction k as [|k IHk]; intros Hk; [by left|].
      destruct (IHk ltac:(lia)) as [Efk|Hdu]; [|by right].
      destruct (Hself (S k) ltac:(lia) ltac:(lia)) as (t & Hkt & Hvt & HJ).
      rewrite Nat.sub_succ, Nat.sub_0_r in Hkt, HJ.
      pose proof (Forall_lookup_1 _ _ _ _ IH Hkt) as IHt.
      destruct (IHt Hvt _ _ _ _ (κ :: π'') HJ Hπ) as [E1|(a & t' & Ho & Hpos & Hty & Hst & i & i' & Hi & Hi' & Hlt)].
      - left. by rewrite E1, Efk.
      - right. exists ((m + k) :: a), t'. split_and!; [by rewrite occ_node, Hkt|done|done|by rewrite <-Efk|].
        destruct (CurLe_at _ _ _ _ (Hfc (S k) Hk) Hi') as (i'' & Hi'' & Hle).
        exists i, i''. split_and!; [by rewrite <-(root_at_proj _ _ _ _ Efk)|done|lia]. }
    destruct (HB3 p ltac:(lia)) as [Efp|Hdu]; [|by right].
    left. by rewrite Hout.
  Qed.

  (** The two alternatives exclude each other: case 2's indices differ. *)
  Lemma DecUse_not_eq t ρ c τ c' π : DecUse t ρ c τ c' π → proj c' π ≠ proj c π.
  Proof.
    intros (_ & _ & _ & _ & _ & _ & i & i' & Hi & Hi' & Hlt) E.
    rewrite (root_at_proj _ _ _ _ E), Hi in Hi'. injection Hi' as ->. lia.
  Qed.

  (** lem:vwf-decomp, as the source states it, at the derivation [t]:
      exactly one of (1) [c'↓π = c↓π], the whole sub-cursor, and (2) an
      occurrence in [t] of a node at [ρ.π] and type [typeAt(τ, π)] whose own
      start cursor is [c↓π], with [c(π) < c'(π)]. "Exactly one" is of the
      alternatives; the witnessing occurrence need not be unique. *)
  Theorem lem_vwf_decomp St t ρ c τ c' π :
    WfDecl DD → WriteOnce St → Valid DD St t → vconcl t = VJ ρ c τ c' → PathOf DD τ π →
    (proj c' π = proj c π ∨ DecUse t ρ c τ c' π) ∧ ¬ (proj c' π = proj c π ∧ DecUse t ρ c τ c' π).
  Proof.
    intros Hwf _ Hv Hc Hπ. split; [by eapply vwf_decomp_tree|].
    intros [E Hdu]. by apply (DecUse_not_eq _ _ _ _ _ _ Hdu).
  Qed.

  (** In a traversal, an unchanged root index at a path of [τ] forces the
      whole sub-cursor there to be unchanged: case 2 raises the index. This
      is a consequence of the lemma, not its reading; for two arbitrary
      cursors, agreement at [π]'s root index does not give agreement of
      their sub-cursors ([Examples.VWFMeta.ex_root_index_not_enough]). *)
  Corollary vwf_root_eq_proj St t ρ c τ c' π :
    WfDecl DD → Valid DD St t → vconcl t = VJ ρ c τ c' → PathOf DD τ π →
    root_at c' π = root_at c π → proj c' π = proj c π.
  Proof.
    intros Hwf Hv Hc Hπ E. destruct (vwf_decomp_tree St t Hwf Hv ρ c τ c' π Hc Hπ) as [?|Hdu]; [done|].
    destruct Hdu as (_ & _ & _ & _ & _ & _ & i & i' & Hi & Hi' & Hlt). rewrite E, Hi in Hi'. injection Hi' as ->. lia.
  Qed.

  (** The witness is a valid subderivation: its own judgment
      [S ⊢^{ρ.π}_val c↓π : typeAt(τ, π) ⇝ g] is derivable, at its own end
      cursor [g]. *)
  Corollary lem_vwf_decomp_valid St t ρ c τ c' π :
    Valid DD St t → DecUse t ρ c τ c' π →
    ∃ a t' c0 τ0, occ t a = Some t' ∧ Valid DD St t' ∧ proj c π = Some c0 ∧ TypeAt DD τ π τ0 ∧
      VWF DD St (pos_extend ρ π) c0 τ0 (vj_out (vconcl t')).
  Proof.
    intros Hv (a & t' & Ho & Hpos & Hty & Hst & _). pose proof (occ_valid _ _ _ _ Hv Ho) as Hv'.
    exists a, t', (vj_in (vconcl t')), (vj_ty (vconcl t')). split_and!; [done|done|done|done|].
    rewrite <-Hpos. by apply VWF_of_tree.
  Qed.
End traversal.
