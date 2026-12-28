(** * lem:creal-wellfounded: realization makes predecessor roots well founded

    The source states the lemma under write-once and [⊢ S; C; M] (realization).
    Its proof reads one more fact it does not list, made explicit here:
    [M]'s formation ([MWF], gr:environments-menv), the grammar's own
    condition on runtime maps: a resolved cursor is a cursor of its
    position's type ([MRes_typed]), and resolution is functional
    ([MRes_functional]), so [M(L^ρ)] and its rank are defined.

    **The path set is finite by cursor formation**, not by [⊢data]: a
    cursor is a finite tree whose entry keys at each depth are exactly the
    factored positions there, so a type with a cursor has finitely many
    paths ([IsCursor_paths_finite], as in the Lean development's
    [IsCursor.pathOf_finite]). [WfDecl] is not needed. The rank
    [rank_on P c] is read over any enumeration [P] of the paths of the
    position's type; one exists wherever [M] is defined
    ([creal_rank_defined]), and any two duplicate-free ones give one sum
    ([rank_on_enum]). Under [WfDecl], [paths_of] is such an enumeration
    and [path_rank] is the rank at it ([path_rank_on]); the [_WfDecl]
    forms are kept as wrappers.

    Write-once is kept as the source's hypothesis; no step reads it (a
    traversal's tag reads already carry it). Neither constraint
    acyclicity, [StoreWF], nor the straddler clause is assumed: acyclicity
    and the chain roots' existence are derived from the rank.

    The four items:
    - item 1 ([creal_rank_lt]): a recorded predecessor edge [Pred C l l']
      ([C(l')] names [l], by [advanceTags], [after] or [advanceField], at one
      position) strictly raises the rank from [l] to [l'];
    - item 2 ([creal_acyclic], [creal_no_poschain_cycle]): no cycle of
      recorded predecessor edges, whatever forms it mixes;
    - item 3 ([creal_chainroot_total]): [ChainRoot C l] is defined at every
      [l] that [M] resolves. Chain-root traversal follows [advanceField]
      links only ([ChainRoot]), from a key back to the location its entry
      names;
    - item 4 ([creal_chainroot_unique]): its value is unique
      ([ChainRoot_functional], needing no hypothesis).

    **The type reasoning.** At an [advanceField] entry the source argues
    "its own signature makes [g] a cursor of [TypeOfField(K, j)], so
    [τ' = TypeOfField(K, j)]". That inference is not valid: one cursor can
    inhabit the layouts of two distinct types, so [g ∈ LayoutCursor(τ')] and
    [g ∈ LayoutCursor(TypeOfField(K, j))] do not make the types equal
    ([Examples.CrealWF.ex_field_type_pitfall]). The theorem does not need
    it. The proof compares cursors in the shape-free order [CurLe]
    ([SoCal.Results.VWFMeta]): a traversal's end has its start's projection
    domain and stands at or above it, whatever types the cursors are read
    at. So the replaced entry's comparison is made on the entry's own
    paths, which are exactly the paths of [TypeOfField(K, j)] the rank reads
    below [(K, j)] ([CurLe_replace]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store
  Syntax Envs Resolve Results.Resolve Traversal Results.Traversal Typing Chains Results.Chains Alloc
  Results.Alloc Results.VWFMeta Rank.

(** ** Sums *)

Lemma sumw_le {A} (f g : A → nat) l :
  (∀ y, y ∈ l → f y ≤ g y) → sum_list_with f l ≤ sum_list_with g l.
Proof.
  induction l as [|y l IH]; simpl; [lia|]. intros H.
  pose proof (H y ltac:(apply elem_of_list_here)). pose proof (IH ltac:(intros z Hz; apply H; by apply elem_of_list_further)). lia.
Qed.

(** Pointwise at or above, and strictly above at one member: strictly
    above in sum. *)
Lemma sumw_lt {A} (f g : A → nat) l x :
  (∀ y, y ∈ l → f y ≤ g y) → x ∈ l → f x < g x → sum_list_with f l < sum_list_with g l.
Proof.
  induction l as [|y l IH]; simpl; intros H Hx Hlt; [by apply not_elem_of_nil in Hx|].
  pose proof (H y ltac:(apply elem_of_list_here)) as Hy.
  assert (Hl : ∀ z, z ∈ l → f z ≤ g z) by (intros z Hz; apply H; by apply elem_of_list_further).
  apply elem_of_cons in Hx as [->|Hx].
  - pose proof (sumw_le f g l Hl). lia.
  - pose proof (IH Hl Hx Hlt). lia.
Qed.

Lemma sumw_perm {A} (f : A → nat) l1 l2 : l1 ≡ₚ l2 → sum_list_with f l1 = sum_list_with f l2.
Proof. induction 1; simpl; lia. Qed.

(** A finite union of finite sets is finite. *)
Lemma fin_union {A B} (xs : list A) (Q : A → B → Prop) :
  (∀ x, x ∈ xs → ∃ l : list B, ∀ b, b ∈ l ↔ Q x b) → ∃ L : list B, ∀ b, b ∈ L ↔ ∃ x, x ∈ xs ∧ Q x b.
Proof.
  induction xs as [|x xs IH]; intros H.
  - exists []. intros b. split; [by intros ?%elem_of_nil|by intros (? & ?%elem_of_nil & _)].
  - destruct (H x ltac:(apply elem_of_list_here)) as [l Hl].
    destruct IH as [L HL]; [intros y Hy; apply H; by apply elem_of_list_further|].
    exists (l ++ L). intros b. rewrite elem_of_app, Hl, HL. split.
    + intros [Hb|(y & Hy & Hb)]; [exists x; split; [apply elem_of_list_here|done]|].
      exists y. split; [by apply elem_of_list_further|done].
    + intros (y & Hy & Hb). apply elem_of_cons in Hy as [->|Hy]; [by left|right; eauto].
Qed.

(** ** Finitely many paths, from cursor formation *)

Section finite.
  Context {DD : Decls}.

  (** A type with a layout cursor has finitely many paths: by induction on
      the cursor, every path is the key path of one of its entries. No
      condition on the declarations is read. *)
  Lemma IsCursor_paths_finite τ c : IsCursor DD τ c → ∃ P : list Path, NoDup P ∧ ∀ π, π ∈ P ↔ PathOf DD τ π.
  Proof.
    intros Hc. cut (∃ P : list Path, ∀ π, π ∈ P ↔ PathOf DD τ π).
    { intros [P HP]. exists (remove_dups P). split; [apply NoDup_remove_dups|]. intros π. by rewrite elem_of_remove_dups. }
    induction Hc as [τ i s fty Hdom Hty Hsub IH].
    destruct (fin_union (map_to_list s) (λ kc π, ∃ π', π = kc.1 :: π' ∧ PathOf DD (fty kc.1) π')) as [L HL].
    { intros [κ c'] Hkc. apply elem_of_map_to_list in Hkc. destruct (IH κ c' Hkc) as [l Hl].
      exists (cons κ <$> l). intros b. rewrite elem_of_list_fmap. simpl. split.
      - intros (π' & -> & Hp). exists π'. split; [done|]. by apply Hl.
      - intros (π' & -> & Hp). exists π'. split; [done|]. by apply Hl. }
    exists ([] :: L). intros π. rewrite elem_of_cons, HL. split.
    - intros [->|([κ c'] & Hkc & π' & -> & Hp)]; [constructor|]. apply elem_of_map_to_list in Hkc. simpl in *.
      apply (PathOf_cons _ _ (fty κ)); [apply Hdom; by eexists|by eapply Hty|done].
    - destruct π as [|κ π']; intros Hp; [by left|right].
      inversion Hp as [|τ' τj κ' π'' Hf Htf Hp' E1 E2]; subst.
      destruct (proj2 (Hdom κ) Hf) as [c' Hs]. exists (κ, c'). split; [by apply elem_of_map_to_list|].
      exists π'. split; [done|]. simpl. by rewrite (TypeOfField_functional _ _ _ _ (Hty κ c' Hs) Htf).
  Qed.
End finite.

(** The rank over an enumeration [P] of the path set. *)
Definition rank_on (P : list Path) (c : cursor) : nat := sum_list_with (λ α, default 0 (root_at c α)) P.

Lemma path_rank_on DD τ c : path_rank DD τ c = rank_on (remove_dups (paths_of DD τ)) c.
Proof. reflexivity. Qed.

(** Any two duplicate-free enumerations of one set give one rank. *)
Lemma rank_on_enum P1 P2 c : NoDup P1 → NoDup P2 → (∀ α, α ∈ P1 ↔ α ∈ P2) → rank_on P1 c = rank_on P2 c.
Proof. intros H1 H2 H. apply sumw_perm, NoDup_Permutation; done. Qed.

(** Forward in [CurLe], strictly at one enumerated path: the rank rises. *)
Lemma rank_on_lt P c c' α :
  CurLe c c' → α ∈ P → (∃ i i', root_at c α = Some i ∧ root_at c' α = Some i' ∧ i < i') →
  rank_on P c < rank_on P c'.
Proof.
  intros Hle Hα (i & i' & Hi & Hi' & Hlt). unfold rank_on. apply (sumw_lt _ _ _ α); [|done|by rewrite Hi, Hi'].
  intros β _. destruct (root_at c β) as [j|] eqn:Hj; simpl; [|lia].
  destruct (CurLe_at _ _ _ _ Hle Hj) as (j' & -> & ?). done.
Qed.

Section rank.
  Context {DD : Decls}.

  (** The rank's enumeration is duplicate-free and enumerates exactly the
      paths of [τ]. *)
  Lemma rank_paths τ α : WfDecl DD → α ∈ remove_dups (paths_of DD τ) ↔ PathOf DD τ α.
  Proof. intros Hwf. rewrite elem_of_remove_dups. by apply paths_of_spec. Qed.

  (** Enumeration independence: any duplicate-free enumeration of the
      paths of [τ] gives the same sum. *)
  Theorem rank_enum τ c l :
    WfDecl DD → NoDup l → (∀ α, α ∈ l ↔ PathOf DD τ α) →
    path_rank DD τ c = sum_list_with (λ α, default 0 (root_at c α)) l.
  Proof.
    intros Hwf Hnd Hl. unfold path_rank. apply sumw_perm. apply NoDup_Permutation.
    - apply NoDup_remove_dups.
    - done.
    - intros α. rewrite rank_paths by done. by rewrite Hl.
  Qed.

  (** Forward in [CurLe], strictly at one path of [τ]: the rank rises. *)
  Theorem rank_lt τ c c' α :
    WfDecl DD → CurLe c c' → PathOf DD τ α →
    (∃ i i', root_at c α = Some i ∧ root_at c' α = Some i' ∧ i < i') →
    path_rank DD τ c < path_rank DD τ c'.
  Proof.
    intros Hwf Hle Hα (i & i' & Hi & Hi' & Hlt). unfold path_rank.
    apply (sumw_lt _ _ _ α).
    - intros β _. destruct (root_at c β) as [j|] eqn:Hj; simpl.
      + destruct (CurLe_at _ _ _ _ Hle Hj) as (j' & -> & ?). simpl. done.
      + lia.
    - by apply rank_paths.
    - rewrite Hi, Hi'. done.
  Qed.

  Lemma rank_le τ c c' : CurLe c c' → path_rank DD τ c ≤ path_rank DD τ c'.
  Proof.
    intros Hle. unfold path_rank. apply sumw_le. intros β _.
    destruct (root_at c β) as [j|] eqn:Hj; simpl; [|lia].
    destruct (CurLe_at _ _ _ _ Hle Hj) as (j' & -> & ?). done.
  Qed.
End rank.

Section creal.
  Context {DD : Decls} {Θ : Theta}.

  (** A resolved location's position has a type. *)
  Lemma MRes_TyAt M l c : MKeysTyped DD Θ M → MRes DD Θ M l c → ∃ τ, TyAt DD Θ (loc_pos l) τ ∧ IsCursor DD τ c.
  Proof. intros Hty Hr. destruct (MRes_typed _ _ _ Hty Hr) as (τR & τ & HR & Ht & Hc). exists τ. by split; [exists τR|]. Qed.

  (** A realized entry resolves its key. *)
  Lemma Realizes_key S M l le : Realizes DD Θ S M l le → MDef DD Θ M l.
  Proof. destruct 1; by eexists. Qed.

  (** A recorded predecessor is resolved, at the key's position. *)
  Lemma Pred_resolved S C M l l' : CReal DD Θ S C M → Pred C l l' → MDef DD Θ M l ∧ MDef DD Θ M l'.
  Proof.
    intros Hcr [Hpos [(K & HK)|[(τ & HK)|(K & k & t & HK)]]];
      pose proof (Hcr _ _ HK) as Hr; (split; [|by eapply Realizes_key]).
    - inversion Hr; subst. by eexists.
    - inversion Hr; subst. by eexists.
    - inversion Hr; subst. by eexists.
  Qed.

  (** The rank is defined: wherever [M] is defined, the position has a
      type with a finite, duplicate-free enumeration of its paths. *)
  Lemma creal_rank_defined M l :
    MWF DD Θ M → MDef DD Θ M l → ∃ τ (P : list Path), TyAt DD Θ (loc_pos l) τ ∧ NoDup P ∧ ∀ α, α ∈ P ↔ PathOf DD τ α.
  Proof.
    intros [Hty _] [c Hc]. destruct (MRes_TyAt _ _ _ Hty Hc) as (τ & Hτ & Hcur).
    destruct (IsCursor_paths_finite _ _ Hcur) as (P & HP & HPe). by exists τ, P.
  Qed.

  (** Item 1: every recorded predecessor edge strictly raises the rank,
      read at the one position's type over any enumeration [P] of its
      paths. By form:
      - [advanceTags]: [M(l') = tagNext(M(l))], one more at [ε];
      - [after]: a traversal from [M(l)] to [M(l')] ([vwf_curle]), strictly
        more at [ε];
      - [advanceField]: [M(l') = M(l)[(K,j) := g]] for a traversal from the
        entry at [(K,j)] to [g]; unchanged off that key, forward below it,
        strictly more at [(K,j)]. No type equality is used. *)
  Theorem creal_rank_lt_on S C M l l' τ c c' P :
    MWF DD Θ M → WriteOnce S → CReal DD Θ S C M →
    Pred C l l' → TyAt DD Θ (loc_pos l') τ → MRes DD Θ M l c → MRes DD Θ M l' c' →
    (∀ α, α ∈ P ↔ PathOf DD τ α) → rank_on P c < rank_on P c'.
  Proof.
    intros [Hty Hu] _ Hcr [Hpos Hform] Hτ Hc Hc' HP.
    assert (H0 : [] ∈ P) by (apply HP; constructor).
    destruct Hform as [(K & HK)|[(τ' & HK)|(K & k & t & HK)]]; pose proof (Hcr _ _ HK) as Hr.
    - inversion Hr as [| l0 K0 c1 c0 Hp H1 H0' E| |]; subst.
      rewrite (MRes_functional _ _ _ _ Hu Hc' H1), (MRes_functional _ _ _ _ Hu Hc H0').
      apply (rank_on_lt P c0 (tag_next c0) []); [apply CurLe_tag_next|done|].
      exists (cur_idx c0), (cur_idx c0 + 1). split_and!; [done|unfold root_at; simpl; f_equal; lia|lia].
    - inversion Hr as [| |τ0 l0 c1 c0 Hp H1 H0' Hw|]; subst.
      rewrite (MRes_functional _ _ _ _ Hu Hc' H1), (MRes_functional _ _ _ _ Hu Hc H0').
      destruct (vwf_curle _ _ _ _ _ Hw) as [Hle Hlt].
      apply (rank_on_lt P c0 c1 []); [done|done|]. by exists (cur_idx c0), (cur_idx c1).
    - inversion Hr as [| | |l0 K0 j0 t0 c1 c0 cj g Hp H1 H0' Hcj Hw E]; subst.
      rewrite (MRes_functional _ _ _ _ Hu Hc' H1), (MRes_functional _ _ _ _ Hu Hc H0').
      destruct (vwf_curle _ _ _ _ _ Hw) as [Hle Hlt]. rewrite proj_single in Hcj.
      (* [(K,j)] is a path of the position's type: the predecessor's cursor
         has an entry there, and is a cursor of that type *)
      destruct (MRes_TyAt _ _ _ Hty H0') as (τ0 & Hτ0 & Hcur). rewrite Hpos in Hτ0.
      rewrite (TyAt_functional _ _ _ Hτ0 Hτ) in Hcur.
      assert (Hp1 : PathOf DD τ [MkKey K k]).
      { apply (proj_defined_iff _ _ _ Hcur). rewrite proj_single, Hcj. by eexists. }
      apply (rank_on_lt P c0 (replace c0 (MkKey K k) g) [MkKey K k]); [by eapply CurLe_replace|by apply HP|].
      exists (cur_idx cj), (cur_idx g). split_and!; [|by unfold root_at; rewrite proj_replace_eq|done].
      unfold root_at. by rewrite proj_single, Hcj.
  Qed.

  (** Item 1 at [path_rank], under [⊢data]: [paths_of] enumerates the
      path set there. *)
  Theorem creal_rank_lt S C M l l' τ c c' :
    WfDecl DD → MWF DD Θ M → WriteOnce S → CReal DD Θ S C M →
    Pred C l l' → TyAt DD Θ (loc_pos l') τ → MRes DD Θ M l c → MRes DD Θ M l' c' →
    path_rank DD τ c < path_rank DD τ c'.
  Proof.
    intros Hwf HM Hwo Hcr Hp Hτ Hc Hc'. rewrite !path_rank_on.
    apply (creal_rank_lt_on S C M l l' τ); [done..|]. intros α. by apply rank_paths.
  Qed.

  (** Recorded edges stay at one position. *)
  Lemma tc_Pred_pos C l l' : tc (Pred C) l l' → loc_pos l = loc_pos l'.
  Proof. induction 1 as [x y [Hp _]|x y z [Hp _] _ IH]; [done|congruence]. Qed.

  (** Along any path of recorded edges the rank rises. *)
  Lemma creal_tc_rank_lt S C M l l' τ c c' P :
    MWF DD Θ M → WriteOnce S → CReal DD Θ S C M →
    tc (Pred C) l l' → TyAt DD Θ (loc_pos l') τ → MRes DD Θ M l c → MRes DD Θ M l' c' →
    (∀ α, α ∈ P ↔ PathOf DD τ α) → rank_on P c < rank_on P c'.
  Proof.
    intros HM Hwo Hcr Htc. revert c c'. induction Htc as [x y Hxy|x y z Hxy Hyz IH]; intros c c' Hτ Hc Hc' HP.
    - by eapply creal_rank_lt_on.
    - destruct (Pred_resolved _ _ _ _ _ Hcr Hxy) as [_ [cy Hcy]].
      pose proof (tc_Pred_pos _ _ _ Hyz) as Hp. rewrite <-Hp in Hτ.
      pose proof (creal_rank_lt_on _ _ _ _ _ _ _ _ P HM Hwo Hcr Hxy Hτ Hc Hcy HP). rewrite Hp in Hτ.
      pose proof (IH cy c' Hτ Hcy Hc' HP). lia.
  Qed.

  (** Item 2: the recorded predecessor edges are acyclic, at every
      position, whatever forms a cycle mixes. *)
  Theorem creal_acyclic S C M l :
    MWF DD Θ M → WriteOnce S → CReal DD Θ S C M → ¬ tc (Pred C) l l.
  Proof.
    intros HM Hwo Hcr Htc.
    assert (Hy : ∃ y, Pred C l y) by (inversion Htc; eauto).
    destruct Hy as [y Hxy]. destruct (Pred_resolved _ _ _ _ _ Hcr Hxy) as [[c Hc] _].
    destruct (creal_rank_defined M l HM ltac:(by exists c)) as (τ & P & Hτ & _ & HP).
    pose proof (creal_tc_rank_lt _ _ _ _ _ _ _ _ P HM Hwo Hcr Htc Hτ Hc Hc HP). lia.
  Qed.

  (** A position chain of two or more entries runs along recorded edges
      from its first entry to its last. *)
  Lemma PosChain_tc C ρ l ls : PosChain C ρ (l :: ls) → ls ≠ [] → ∃ lk, last ls = Some lk ∧ tc (Pred C) l lk.
  Proof.
    revert l. induction ls as [|y ls IH]; intros l Hc Hne; [done|].
    destruct Hc as (_ & Hf & Hstep). pose proof (Hstep 0 l y eq_refl eq_refl) as Hly.
    destruct ls as [|z ls'].
    - exists y. split; [done|]. by apply tc_once.
    - destruct (IH y) as (lk & Hlk & Htc); [|done|].
      + split_and!; [done|by apply Forall_inv_tail in Hf|]. intros i a b Ha Hb. by apply (Hstep (S i)).
      + exists lk. split; [done|]. by eapply tc_l.
  Qed.

  (** Item 2, in the source's terms: no position chain
      [L_0, …, L_n = L_0] with [n ≥ 1]. *)
  Corollary creal_no_poschain_cycle S C M ρ l ls lk :
    MWF DD Θ M → WriteOnce S → CReal DD Θ S C M →
    PosChain C ρ (l :: ls) → last ls = Some lk → lk ≠ l.
  Proof.
    intros HM Hwo Hcr Hc Hl <-. destruct ls as [|y ls]; [done|].
    destruct (PosChain_tc _ _ _ _ Hc ltac:(done)) as (lk' & Hlk & Htc). rewrite Hl in Hlk. injection Hlk as <-.
    by apply (creal_acyclic S C M lk).
  Qed.

  (** Item 3: [ChainRoot C l] is defined at every location [M] resolves, by
      induction on the rank over one enumeration of the position's paths:
      an [advanceField] key's predecessor ranks strictly lower. *)
  Theorem creal_chainroot_total S C M l :
    MWF DD Θ M → WriteOnce S → CReal DD Θ S C M → MDef DD Θ M l → ∃ r, ChainRoot C l r.
  Proof.
    intros HM Hwo Hcr Hl. destruct (creal_rank_defined M l HM Hl) as (τ & P & Hτ & _ & HP).
    destruct Hl as [c Hc].
    remember (rank_on P c) as n eqn:Hn. revert l c Hτ Hc Hn.
    induction n as [n IH] using lt_wf_ind. intros l c Hτ Hc Hn.
    destruct (C !! l) as [le|] eqn:HC.
    2:{ exists l. apply CR_base. intros (l' & K & j & t & H). by rewrite HC in H. }
    destruct le as [R τ0|l' K|t|l' K k t].
    1-3: exists l; apply CR_base; intros (l'' & K'' & j & t' & H); by rewrite HC in H.
    pose proof (Hcr _ _ HC) as Hr. inversion Hr as [| | |l0 K0 j0 t0 c1 c0 cj g Hp H1 H0 Hcj Hw E]; subst.
    assert (Hpred : Pred C l' l) by (split; [done|right; right; by exists K, k, t]).
    rewrite <-Hp in Hτ.
    pose proof (creal_rank_lt_on _ _ _ _ _ _ _ _ P HM Hwo Hcr Hpred ltac:(by rewrite <-Hp) H0 Hc HP) as Hlt.
    destruct (IH (rank_on P c0) ltac:(lia) l' c0 Hτ H0 eq_refl) as [r Hroot].
    exists r. by eapply CR_step.
  Qed.

  (** Item 4: the chain root's value is unique. *)
  Theorem creal_chainroot_unique C l r1 r2 : ChainRoot C l r1 → ChainRoot C l r2 → r1 = r2.
  Proof. apply ChainRoot_functional. Qed.

  (** The four items together, at the source's statement and its explicit
      ambient hypotheses (write-once, realization, and [M]'s formation).
      The rank's definedness is the first conjunct; item 1 also states
      that [M] is defined at both ends of a recorded edge. *)
  Theorem lem_creal_wellfounded S C M :
    MWF DD Θ M → WriteOnce S → CReal DD Θ S C M →
    (∀ l, MDef DD Θ M l → ∃ τ (P : list Path), TyAt DD Θ (loc_pos l) τ ∧ NoDup P ∧ ∀ α, α ∈ P ↔ PathOf DD τ α) ∧
    (∀ l l', Pred C l l' → MDef DD Θ M l ∧ MDef DD Θ M l' ∧
       ∀ τ c c' P, TyAt DD Θ (loc_pos l') τ → MRes DD Θ M l c → MRes DD Θ M l' c' →
         (∀ α, α ∈ P ↔ PathOf DD τ α) → rank_on P c < rank_on P c') ∧
    (∀ l, ¬ tc (Pred C) l l) ∧
    (∀ l, MDef DD Θ M l → ∃ r, ChainRoot C l r) ∧
    (∀ l r1 r2, ChainRoot C l r1 → ChainRoot C l r2 → r1 = r2).
  Proof.
    intros HM Hwo Hcr. split_and!.
    - intros l. by apply creal_rank_defined.
    - intros l l' Hp. destruct (Pred_resolved _ _ _ _ _ Hcr Hp) as [Hl Hl'].
      split_and!; [done|done|]. intros. by eapply creal_rank_lt_on.
    - intros l. by eapply creal_acyclic.
    - intros l. by eapply creal_chainroot_total.
    - apply ChainRoot_functional.
  Qed.

  (** The same at [path_rank], under [⊢data] (the form first stated at
      CORRESPONDENCE-HISTORY.md#reading-94). *)
  Corollary lem_creal_wellfounded_WfDecl S C M :
    WfDecl DD → MWF DD Θ M → WriteOnce S → CReal DD Θ S C M →
    (∀ l l' τ c c', Pred C l l' → TyAt DD Θ (loc_pos l') τ → MRes DD Θ M l c → MRes DD Θ M l' c' →
       path_rank DD τ c < path_rank DD τ c') ∧
    (∀ l, ¬ tc (Pred C) l l) ∧
    (∀ l, MDef DD Θ M l → ∃ r, ChainRoot C l r) ∧
    (∀ l r1 r2, ChainRoot C l r1 → ChainRoot C l r2 → r1 = r2).
  Proof.
    intros Hwf HM Hwo Hcr. destruct (lem_creal_wellfounded S C M HM Hwo Hcr) as (_ & _ & H2 & H3 & H4).
    split_and!; [|done..]. intros. by eapply creal_rank_lt.
  Qed.

  (** ** At observed allocation entries *)

  (** Every observed allocation entry has a chain root: allocation
      well-formedness resolves the entry, and realization does the rest. No
      straddler clause is read. *)
  Corollary chainroot_at_entry S C M A N R π E :
    MWF DD Θ M → WriteOnce S → CReal DD Θ S C M → AllocWF DD Θ S M A N →
    Observe DD Θ A R π (OLoc E) → ∃ r, ChainRoot C E r.
  Proof.
    intros HM Hwo Hcr [_ Hent] Ho. destruct (Hent _ _ _ Ho) as (c & τ & Hc & _).
    eapply creal_chainroot_total; [done|done|done|by exists c].
  Qed.
End creal.
