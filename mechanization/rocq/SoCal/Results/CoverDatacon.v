(** * lem:cover-datacon: consumable-value accounting after construction

    The Rocq counterpart of Lean's [lem_cover_datacon] with its transport
    lemmas [VWF.extend_reads], [VWF.reads_addrs], [memberReads_of_vwf] and
    [endOf_reads_extend] ([Results/CoverDatacon.lean]), read in
    [Results/PreservationDC.lean].

    The setting is the one fixed before lem:writeonce-datacon in
    [socal-design.tex] ([SoCal.Results.DCStep]): a T-DataConstructor node
    [J] at [Θ], destination [l = L^{R.π}] ([ρ = R.π]), building [K] with
    [m] factored and [p] self-recursive fields, the root of a valid
    derivation; [M] of its sort ([MWF]); [S] a write log at [AllocPos M];
    the store clauses at [J]'s input components; [M(l) = ⟨i⟩ CF];
    [S⁺ = S · (ρ[i], K)]; [K_J] ([dc_consumed]); [U' = (U − K_J) ∪ {l}]
    ([dc_U']). The chain walk is read at [J] itself: the derivation of the
    chain-walk section is [J]'s own, at node address [[]].

    - Transport ([cov_VWF_extend] … [cov_walk_extend]), at any extension
      [S'] of [S] at unwritten addresses that is write-once: a member of
      [U] keeps its traversal (the same tree), its end cursor and its read
      set, and no others; every cell a valid tree reads is written in the
      store it is valid at.
    - The destination over [S⁺]: [cov_dest_vwf] (its traversal from
      [⟨i⟩ CF] at the type [ρ] carries, its unique end cursor, none over
      [S]); [cov_dest_children] (the [j]-th factored child of the
      chain-walk tree starts at [d_{j-1}↓(K,j) = M(l)↓(K,j)], which is
      [M(L^{ρ.(K,j)})], the [k]-th self-recursive one at [f_k], which is
      [M(L'^ρ_k)], and each is that member's one derivation, by
      lem:vwf-fun (1)); [cov_dest_reads] (the
      read-set equation [reads(l) = {ρ[i]} ∪ ⋃_{x ∈ K_J} reads(x)], the
      right side over [S]).
    - [cov_consumed_NoDup]: [K_J]'s members are pairwise distinct as
      locations.
    - The three items: [lem_cover_datacon_walk], [lem_cover_datacon_cover]
      with [lem_cover_datacon_cover_all] (every written cell of [S⁺]
      bracketed, no [AllocPos] premise), [lem_cover_datacon_disjoint];
      together [lem_cover_datacon_core] (the clauses read) and
      [lem_cover_datacon] (the source's hypotheses).
    - Degenerate shapes: [cov_end_p0], [cov_end_ppos] ([p > 0], so [p = 1] too),
      [cov_reads_m0], [cov_reads_p0], [cov_dest_nullary] ([n = 0]).

    Deviations and unused hypotheses.
    - The TeX's [ρ[i] ∉ addrs S] ("what case B of lem:write-once gives")
      is not a hypothesis (Lean's [hfr] is): swf:nursery at [J]'s [l ∈ N]
      premise derives it ([cov_fresh]).
    - Rocq's swf:claims-cover quantifies over allocated positions, the TeX's
      item 2 over every written cell; both are proved, the latter from the
      write log ([lem_cover_datacon_cover_all]).
    - The read-set equation is pointwise, the union over [K_J] read through
      [MemberReads], which is functional.
    - [lem_cover_datacon] reads, of [StoreWF], swf:constraints,
      swf:nursery, swf:claims-walk, swf:claims-cover and
      swf:claims-disjoint; the other nine clauses are unused. The core
      reads exactly those five, [WfDecl], [MWF], the write log and [J]'s
      derivation (its rule data and, through the chain walk, its root
      [Θ]; the argument subderivations are not read), all used.
    - The TeX writes the conclusion at [J]'s own [i]; [lem_cover_datacon]
      states it at the unique resolution it derives, the core at any. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Store Results.Store Syntax Envs Results.Envs Resolve
  Results.Resolve Traversal Results.Traversal Results.VWFMeta Deriv Typing Alloc Results.Alloc StoreWF
  Results.ChainWalk Results.Inversion Results.DCStep.

(** ** Transport across an extension *)

Section cov_transport.
  Context {DD : Decls} {Θ : Theta}.

  (** lem:vwf-fun (2) at the judgment ([lem_vwf_fun_extend_VWF] without its
      unused [⊢data]), and its readings: the end cursor and the read set
      of a resolved member carry over unchanged. *)
  Lemma cov_VWF_extend St St' ρ c τ c' :
    Extends St St' → WriteOnce St' → VWF DD St ρ c τ c' → VWF DD St' ρ c τ c'.
  Proof.
    intros Hext Hwo (tr & Hv & Hk)%VWF_iff_tree. apply VWF_iff_tree. exists tr.
    split; [by eapply Valid_extend|done].
  Qed.

  Lemma cov_EndOf_extend St St' M x c :
    Extends St St' → WriteOnce St' → EndOf DD Θ St M x c → EndOf DD Θ St' M x c.
  Proof.
    intros Hext Hwo (c0 & τ & Hc & HT & Hv). exists c0, τ. split_and!; [done|done|by eapply cov_VWF_extend].
  Qed.

  Lemma cov_MemberReads_extend St St' M x X :
    Extends St St' → WriteOnce St' → MemberReads DD Θ St M x X → MemberReads DD Θ St' M x X.
  Proof.
    intros Hext Hwo (c & τ & c' & tr & Hc & HT & Hv & Hk & ->). exists c, τ, c', tr.
    split_and!; [done|done|by eapply Valid_extend|done|done].
  Qed.

  (** Every cell a valid tree reads is written in the store it is valid
      at ([reads_in_addrs]), so every cell of a read set is. *)
  Lemma cov_reads_written St tr a : Valid DD St tr → a ∈ reads tr → a ∈ addrs St.
  Proof. apply reads_in_addrs. Qed.

  Lemma cov_MemberReads_written St M x X a : MemberReads DD Θ St M x X → a ∈ X → a ∈ addrs St.
  Proof. intros (c & τ & c' & tr & _ & _ & Hv & _ & ->). by eapply reads_in_addrs. Qed.

  (** A member of [U] keeps, over [S'], its derivation, its end cursor and
      its read set, and has no others (lem:vwf-fun (1) and (2)). *)
  Lemma cov_member_extend St St' M U x :
    WfDecl DD → MAtomsUnique M → Extends St St' → WriteOnce St' → ClaimsWalk DD Θ St M U → x ∈ U →
    ∃ c τ c' tr, MRes DD Θ M x c ∧ TyAt DD Θ (loc_pos x) τ ∧ Valid DD St tr ∧ Valid DD St' tr ∧
      vconcl tr = VJ (loc_pos x) c τ c' ∧
      (∀ ce, EndOf DD Θ St M x ce ↔ ce = c') ∧ (∀ ce, EndOf DD Θ St' M x ce ↔ ce = c') ∧
      (∀ X, MemberReads DD Θ St M x X ↔ X = reads tr) ∧ (∀ X, MemberReads DD Θ St' M x X ↔ X = reads tr).
  Proof.
    intros Hwf Hu Hext Hwo Hw Hx. destruct (Hw x Hx) as (c & Hc & _ & τ & c' & HT & Hv).
    apply VWF_iff_tree in Hv as (tr & Hvt & Hk).
    assert (He : EndOf DD Θ St M x c') by (exists c, τ; split_and!; [done|done|apply VWF_iff_tree; by exists tr]).
    assert (He' : EndOf DD Θ St' M x c') by by eapply cov_EndOf_extend.
    assert (Hr : MemberReads DD Θ St M x (reads tr)) by (by exists c, τ, c', tr).
    assert (Hr' : MemberReads DD Θ St' M x (reads tr)) by by eapply cov_MemberReads_extend.
    exists c, τ, c', tr. split_and!; [done|done|done|by eapply Valid_extend|done| | | |].
    - intros ce. split; [intros Hce; by eapply EndOf_functional|by intros ->].
    - intros ce. split; [intros Hce; by eapply EndOf_functional|by intros ->].
    - intros X. split; [intros HX; by eapply MemberReads_functional|by intros ->].
    - intros X. split; [intros HX; by eapply MemberReads_functional|by intros ->].
  Qed.

  (** swf:claims-walk transports. *)
  Lemma cov_walk_extend St St' M U :
    Extends St St' → WriteOnce St' → ClaimsWalk DD Θ St M U → ClaimsWalk DD Θ St' M U.
  Proof.
    intros Hext Hwo Hw x Hx. destruct (Hw x Hx) as (c & Hc & Hi & τ & c' & HT & Hv).
    exists c. split_and!; [done| |].
    - rewrite written_at_spec in Hi |- *. by eapply Extends_addrs.
    - exists τ, c'. split; [done|by eapply cov_VWF_extend].
  Qed.
End cov_transport.

(** ** Cursor helpers *)

Lemma cov_root_at_cons c κ c' π : cur_sub c !! κ = Some c' → root_at c (κ :: π) = root_at c' π.
Proof. intros H. unfold root_at. by rewrite proj_cons, H. Qed.

(** [CurLe] read backwards: where the later cursor is defined, so is the
    earlier one, at or below. *)
Lemma cov_CurLe_back c c' π k' : CurLe c c' → root_at c' π = Some k' → ∃ k, root_at c π = Some k ∧ k ≤ k'.
Proof.
  intros H Hk'. destruct (H π) as [Hd Hl].
  assert (Hs : is_Some (root_at c π)) by (apply root_at_is_Some, Hd, root_at_is_Some; by eexists).
  destruct Hs as [k Hk]. exists k. split; [done|]. by apply Hl.
Qed.

Lemma cov_loc_eta l : MkLoc (loc_atom l) (MkPos (pos_region (loc_pos l)) (pos_path (loc_pos l))) = l.
Proof. by destruct l as [? []]. Qed.

(** ** The consumed set as a list, and the bracket *)

(** [K_J]: the [m] factored members [L^{ρ.(K,j)}], then the self-recursive
    ones [L'^ρ_k]. *)
Definition cov_consumed_list (K : Con) (l : Loc) (m : nat) (Ls' : list Atom) : list Loc :=
  ((λ jj, MkLoc (loc_atom l) (pos_extend (loc_pos l) [MkKey K jj])) <$> seq 1 m) ++
  ((λ a, MkLoc a (loc_pos l)) <$> Ls').

Lemma cov_consumed_list_spec K l m Ls' x : x ∈ cov_consumed_list K l m Ls' ↔ dc_consumed K l m Ls' x.
Proof.
  unfold cov_consumed_list, dc_consumed. rewrite elem_of_app, !elem_of_list_fmap. setoid_rewrite elem_of_seq.
  split.
  - intros [(jj & -> & Hj)|(a & -> & Ha)]; [left; exists jj; split_and!; [lia|lia|done]|right; by exists a].
  - intros [(jj & H1 & H2 & ->)|(a & Ha & ->)]; [left; exists jj; split; [done|lia]|right; by exists a].
Qed.

Lemma cov_consumed_dec K l m Ls' x : dc_consumed K l m Ls' x ∨ ¬ dc_consumed K l m Ls' x.
Proof. rewrite <-cov_consumed_list_spec. destruct (decide (x ∈ cov_consumed_list K l m Ls')); auto. Qed.

(** The bracket swf:claims-cover asserts of a cell [ρ[n]]: a member [lu]
    of [U] and a path [π'] of its type with [ρ = loc_pos lu . π'] and
    [M(lu)(π') ≤ n < EndOf(lu)(π')]. *)
Definition cov_Bracketed (DD : Decls) (Θ : Theta) (S : Store) (M : MEnv) (U : LocSet) (ρ : Pos) (n : nat) : Prop :=
  ∃ lu π' τ c ce k1 k2, lu ∈ U ∧ TyAt DD Θ (loc_pos lu) τ ∧ PathOf DD τ π' ∧ ρ = Below (loc_pos lu) π' ∧
    MRes DD Θ M lu c ∧ EndOf DD Θ S M lu ce ∧ root_at c π' = Some k1 ∧ root_at ce π' = Some k2 ∧ k1 ≤ n < k2.

Lemma cov_ClaimsCover_iff DD Θ S M U :
  ClaimsCover DD Θ S M U ↔ ∀ ρ n, AllocPos DD Θ M ρ → n ∈ written_at S ρ → cov_Bracketed DD Θ S M U ρ n.
Proof. reflexivity. Qed.

(** ** The instance *)

Section cov.
  Context {DD : Decls} {FD : list FunDecl}.
  Context (τs : list Ty) (Ls Ls' : list Atom) (Θ : Theta) (Γ : TEnv) (Σ : LocSet) (C : CEnv) (A : AEnv)
    (N U : LocSet) (K : Con) (l : Loc) (vs : list Val) (t : LTy) (A' : AEnv) (N' U' : LocSet)
    (ks : list (rtree TLabel)).
  (** [J]'s derivation. *)
  Context (HvD : TValid DD FD (RNode (MkTLabel (RData τs Ls Ls')
    (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K l vs) t (MkAlCtx A' N' U')))) ks)).
  Context (St : Store) (M : MEnv) (HM : MWF DD Θ M) (Hwf : WfDecl DD) (Hwl : WLog (AllocPos DD Θ M) St)
    (Hcr : CReal DD Θ St C M) (Hnur : Nursery DD Θ St M N) (Hwalk : ClaimsWalk DD Θ St M U).
  Context (i : nat) (CF : gmap Key cursor) (Hc : MRes DD Θ M l (CMk i CF)).

  Local Notation ρ := (loc_pos l).
  Local Notation L := (loc_atom l).
  Local Notation τ := (lty_ty t).
  Local Notation m := (num_factored τs (lty_ty t)).
  Local Notation p := (length τs - num_factored τs (lty_ty t)).
  Local Notation Sp := (snoc St (MkAddr (loc_pos l) i) K).
  Local Notation KJ := (dc_consumed K l (num_factored τs (lty_ty t)) Ls').
  (** The [j]-th factored member [L^{ρ.(K,j)}]. *)
  Local Notation xf jj := (MkLoc (loc_atom l) (pos_extend (loc_pos l) [MkKey K jj])).

  Lemma cov_rule :
    Rule_Data DD τs Ls Ls' (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K l vs) t (MkAlCtx A' N' U')).
  Proof.
    exact (cw_rule _ HvD [] τs Ls Ls' Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) K l vs t (MkAlCtx A' N' U') eq_refl).
  Qed.

  (** lem:chain-walk at [J] itself. *)
  Lemma cov_cw :
    TyAt DD Θ ρ τ ∧ i ∉ written_at St ρ ∧ AllocPos DD Θ M ρ ∧ WLog (AllocPos DD Θ M) Sp ∧
    Extends St Sp ∧ Stamp Sp (MkAddr ρ i) (cells St) ∧
    ∃ c tr, VWF DD Sp ρ (CMk i CF) τ c ∧ Valid DD Sp tr ∧ vconcl tr = VJ ρ (CMk i CF) τ c ∧
      ¬ Valid DD St tr ∧ ChainTree DD Θ M St ρ i CF τ K τs L Ls Ls' tr.
  Proof.
    exact (lem_chain_walk _ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K l vs) t (MkAlCtx A' N' U') HvD eq_refl
      St M HM Hcr Hnur Hwalk [] τs Ls Ls' Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) K l vs t (MkAlCtx A' N' U')
      eq_refl eq_refl (AEnvEq_of_eq A A eq_refl) eq_refl eq_refl i CF Hwl Hc).
  Qed.

  Lemma cov_TyAt : TyAt DD Θ ρ τ.
  Proof. by destruct cov_cw. Qed.

  (** [ρ[i] ∉ addrs S], derived (swf:nursery at [l ∈ N]). *)
  Lemma cov_fresh : MkAddr ρ i ∉ addrs St.
  Proof. rewrite <-written_at_spec. by destruct cov_cw as (_ & ? & _). Qed.

  Lemma cov_ext : Extends St Sp.
  Proof. by destruct cov_cw as (_ & _ & _ & _ & ? & _). Qed.

  Lemma cov_wlog : WLog (AllocPos DD Θ M) Sp.
  Proof. by destruct cov_cw as (_ & _ & _ & ? & _). Qed.

  Lemma cov_wo : WriteOnce Sp.
  Proof. by destruct cov_wlog. Qed.

  Lemma cov_counts : InCtors DD τ K τs ∧ length Ls = m ∧ length Ls' = p.
  Proof. destruct (dc_counts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cov_rule) as (? & _ & _ & ? & ?). done. Qed.

  Lemma cov_dest_U' : l ∈ U'.
  Proof. exact (dc_dest_U' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cov_rule). Qed.

  Lemma cov_U' x : x ∈ U' ↔ (x ∈ U ∧ ¬ KJ x) ∨ x = l.
  Proof. exact (dc_U' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cov_rule x). Qed.

  (** The chain-walk tree, read: its read set, its children and the
      members they belong to, and the order of its cursor sequence
      [M(l) = d_0, …, d_m, f_0, …, f_p]. *)
  Lemma cov_facts :
    ∃ tr (f : nat → cursor),
      Valid DD Sp tr ∧ vconcl tr = VJ ρ (CMk i CF) τ (f p) ∧ ¬ Valid DD St tr ∧
      length (vt_kids tr) = m + p ∧
      (∀ a, a ∈ reads tr ↔ a = MkAddr ρ i ∨ ∃ k, k ∈ vt_kids tr ∧ a ∈ reads k) ∧
      (∀ k, k ∈ vt_kids tr → (∃ jj, 1 ≤ jj ∧ jj ≤ m ∧ vt_kids tr !! (jj - 1) = Some k) ∨
         (∃ kk a, Ls' !! kk = Some a ∧ vt_kids tr !! (m + kk) = Some k)) ∧
      (∀ jj, 1 ≤ jj → jj ≤ m → ∃ kj cj τj gj, vt_kids tr !! (jj - 1) = Some kj ∧ Valid DD St kj ∧
         vconcl kj = VJ (pos_extend ρ [MkKey K jj]) cj τj gj ∧ CF !! MkKey K jj = Some cj ∧
         MRes DD Θ M (xf jj) cj ∧ InFac DD τ (MkKey K jj) ∧ TypeOfField DD K jj τj ∧
         TyAt DD Θ (pos_extend ρ [MkKey K jj]) τj ∧ cur_sub (f 0) !! MkKey K jj = Some gj ∧
         ∃ dj, vi_d (vt_inst tr) !! (jj - 1) = Some dj ∧ cur_sub dj !! MkKey K jj = Some cj) ∧
      (∀ kk a, Ls' !! kk = Some a → ∃ sk, vt_kids tr !! (m + kk) = Some sk ∧ Valid DD St sk ∧
         vconcl sk = VJ ρ (f kk) τ (f (S kk)) ∧ MRes DD Θ M (MkLoc a ρ) (f kk) ∧
         vi_f (vt_inst tr) !! kk = Some (f kk)) ∧
      CurLe (CMk i CF) (f 0) ∧ (∀ k1 k2, k1 ≤ k2 → k2 ≤ p → CurLe (f k1) (f k2)) ∧
      (∀ k1 k2, k1 < k2 → k2 ≤ p → cur_idx (f k1) < cur_idx (f k2)) ∧
      (p = 0 → ∃ am dm, (L :: Ls) !! m = Some am ∧ MRes DD Θ M (MkLoc am ρ) dm ∧ f 0 = tag_next dm) ∧
      (m = 0 → f 0 = tag_next (CMk i CF)).
  Proof.
    destruct cov_cw as (HT & _ & _ & _ & _ & _ & c & tr & _ & Hv & Hk & Hnv & Htr).
    destruct cov_counts as (HK & HLs & HLs').
    destruct HM as [Hkt Hu].
    destruct tr as [r kids].
    destruct (node_view _ _ _ Hv) as (d & g & f & τf & cj & Hok & Hlen & Hd0 & Hfac & Hf0 & Hself & Hout).
    destruct Htr as (Hpos & Hi & HCF & Hty & Hcon & Hflds & _ & Hm & Hp & _ & _ & _ & Hfres &
      (facs & selfs & Hkids & Hlf & Hls & Hfv & Hsv) & Hend0 & _).
    cbn [vt_inst vt_kids] in *.
    rewrite ?Hm, ?Hp, ?Hcon, ?Hpos, ?Hty, ?Hflds in Hfac.
    rewrite ?Hm, ?Hp, ?Hcon, ?Hpos, ?Hty, ?Hflds in Hf0.
    rewrite ?Hm, ?Hp, ?Hcon, ?Hpos, ?Hty, ?Hflds in Hself.
    rewrite ?Hm, ?Hp in Hout. rewrite ?Hm, ?Hp in Hlen.
    unfold vi_in in Hd0. rewrite Hi, HCF in Hd0.
    assert (Hco : c = vi_out r).
    { change (vj_out (VJ ρ (CMk i CF) τ c) = vj_out (vconcl (VNode r kids))). by rewrite Hk. }
    assert (Hcur : IsCursor DD τ (CMk i CF)).
    { destruct (Valid_sorts _ _ Hv) as [H _]. rewrite Hk in H. exact H. }
    assert (HkSt : ∀ k, k ∈ kids → Valid DD St k).
    { intros k Hk'. rewrite Hkids in Hk'. apply elem_of_app in Hk' as [Hk'|Hk'];
        apply elem_of_list_lookup_1 in Hk' as [j Hj]; [exact (proj1 (Hfv j _ Hj))|exact (proj1 (Hsv j _ Hj))]. }
    (* the factored thread *)
    assert (Hdstep : ∀ j, 1 ≤ j → j ≤ m → d j = replace (d (j - 1)) (MkKey K j) (g j)).
    { intros j Hj1 Hj2. by destruct (Hfac j Hj1 Hj2) as (? & _ & _ & _ & _ & _ & ?). }
    pose proof (thread d g K m Hdstep) as Hth.
    assert (HCFj : ∀ j, 1 ≤ j → j ≤ m → CF !! MkKey K j = Some (cj j)).
    { intros j Hj1 Hj2. destruct (Hfac j Hj1 Hj2) as (_ & _ & _ & _ & _ & Hcj & _).
      destruct (Hth (j - 1) ltac:(lia)) as (_ & Hkeep & _).
      assert (E : cur_sub (d (j - 1)) !! MkKey K j = cur_sub (d 0) !! MkKey K j).
      { apply Hkeep. intros j' ? ? Heq. injection Heq as Heq. lia. }
      rewrite E, Hd0 in Hcj. exact Hcj. }
    assert (Hlenτs : m ≤ length τs) by apply length_filter.
    (* the factored children and their members *)
    assert (HfacX : ∀ jj, 1 ≤ jj → jj ≤ m → ∃ kj cj0 τj gj, kids !! (jj - 1) = Some kj ∧ Valid DD St kj ∧
         vconcl kj = VJ (pos_extend ρ [MkKey K jj]) cj0 τj gj ∧ CF !! MkKey K jj = Some cj0 ∧
         MRes DD Θ M (xf jj) cj0 ∧ InFac DD τ (MkKey K jj) ∧ TypeOfField DD K jj τj ∧
         TyAt DD Θ (pos_extend ρ [MkKey K jj]) τj ∧ cur_sub (f 0) !! MkKey K jj = Some gj ∧
         ∃ dj, vi_d r !! (jj - 1) = Some dj ∧ cur_sub dj !! MkKey K jj = Some cj0).
    { intros jj H1 H2. destruct (Hfac jj H1 H2) as (kj & Hkj & _ & Hkc & Hτj & _ & _).
      exists kj, (cj jj), (τf jj), (g jj).
      (* the child concludes the rule's premise at [d_{jj-1}↓(K,jj)] *)
      assert (Hdj : ∃ dj, vi_d r !! (jj - 1) = Some dj ∧ cur_sub dj !! MkKey K jj = Some (cj jj)).
      { assert (Hfk : facs !! (jj - 1) = Some kj) by (rewrite Hkids, lookup_app_l in Hkj by lia; exact Hkj).
        destruct (Hfv _ _ Hfk) as [_ Hfp].
        apply fac_premise_Some in Hfp as (dj & gj' & τj' & cj' & Hdj & _ & _ & Hcj' & Hkc').
        rewrite Hcon in Hcj'. replace (S (jj - 1)) with jj in Hcj' by lia.
        assert (E1 : vj_in (vconcl kj) = cj jj) by (by rewrite Hkc).
        assert (E2 : vj_in (vconcl kj) = cj') by (by rewrite Hkc').
        exists dj. split; [done|]. rewrite Hcj'. congruence. }
      assert (HIF : InFac DD τ (MkKey K jj)).
      { apply (IsCursor_dom _ _ _ Hcur). cbn [cur_sub]. rewrite (HCFj jj H1 H2). by eexists. }
      assert (HTF : TypeOfField DD K jj (τf jj)).
      { destruct (TypeOfField_exists τ K τs jj (wf_names_unique _ Hwf) HK H1 ltac:(lia)) as (τ' & HTF & Hτ').
        rewrite Hτj in Hτ'. by injection Hτ' as ->. }
      destruct HT as (τR & HR & HTR).
      assert (HTj : TypeAt DD τ [MkKey K jj] (τf jj)) by (econstructor; [exact HIF|exact HTF|constructor]).
      destruct (MRes_proj M L (pos_region ρ) (pos_path ρ) (CMk i CF) τR τ [MkKey K jj] Hkt
        ltac:(by rewrite cov_loc_eta) HR HTR (TypeAt_PathOf _ _ _ HTj)) as (c2 & Hc2 & Hr2).
      rewrite proj_single in Hc2. cbn [cur_sub] in Hc2. rewrite (HCFj jj H1 H2) in Hc2. injection Hc2 as <-.
      split_and!; [done|by apply HkSt; eapply elem_of_list_lookup_2|exact Hkc|by apply HCFj|exact Hr2|done|done| | |].
      - exists τR. split; [exact HR|]. exact (TypeAt_app _ _ _ _ _ HTR HTj).
      - rewrite Hf0, tag_next_sub. destruct (Hth m ltac:(lia)) as (_ & _ & Hdone). by apply Hdone.
      - exact Hdj. }
    (* the self-recursive children and their members *)
    assert (HselfX : ∀ kk a, Ls' !! kk = Some a → ∃ sk, kids !! (m + kk) = Some sk ∧ Valid DD St sk ∧
         vconcl sk = VJ ρ (f kk) τ (f (S kk)) ∧ MRes DD Θ M (MkLoc a ρ) (f kk) ∧ vi_f r !! kk = Some (f kk)).
    { intros kk a Ha. assert (Hkk : kk < p) by (rewrite <-HLs'; by eapply lookup_lt_Some).
      destruct (Hself (S kk) ltac:(lia) ltac:(lia)) as (sk & Hsk & _ & Hskc).
      replace (S kk - 1) with kk in Hsk, Hskc by lia.
      destruct (Hfres kk a Ha) as (fk & Hfk & Hfkr).
      assert (Hsel : selfs !! kk = Some sk).
      { rewrite Hkids, lookup_app_r in Hsk by lia. rewrite Hlf in Hsk. by replace (m + kk - m) with kk in Hsk by lia. }
      destruct (Hsv kk sk Hsel) as [_ Hsp]. apply self_premise_Some in Hsp as (fk' & fk1 & Hfk' & _ & Hsc).
      rewrite Hfk in Hfk'. injection Hfk' as <-. rewrite Hskc in Hsc.
      assert (Hfe : f kk = fk) by (by injection Hsc). rewrite <-Hfe in Hfk, Hfkr.
      exists sk. split_and!; [done|by apply HkSt; eapply elem_of_list_lookup_2|done|done|done]. }
    (* the order of the sequence *)
    assert (HdLe : ∀ j, j ≤ m → CurLe (d 0) (d j)).
    { induction j as [|j IHj]; intros Hj; [apply CurLe_refl|].
      destruct (Hfac (S j) ltac:(lia) ltac:(lia)) as (kj & _ & Hkjv & Hkc & _ & Hcj & Hdj).
      replace (S j - 1) with j in Hcj, Hdj by lia. rewrite Hdj.
      eapply CurLe_trans; [apply IHj; lia|]. eapply CurLe_replace; [exact Hcj|].
      destruct (Valid_curle _ _ Hkjv) as [Hle _]. rewrite Hkc in Hle. exact Hle. }
    assert (HfStep : ∀ k, k < p → CurLe (f k) (f (S k)) ∧ cur_idx (f k) < cur_idx (f (S k))).
    { intros k Hk'. destruct (Hself (S k) ltac:(lia) ltac:(lia)) as (sk & _ & Hskv & Hskc).
      replace (S k - 1) with k in Hskc by lia. pose proof (Valid_curle _ _ Hskv) as Hle.
      rewrite Hskc in Hle. exact Hle. }
    assert (HfLe : ∀ k1 k2, k1 ≤ k2 → k2 ≤ p → CurLe (f k1) (f k2)).
    { intros k1 k2 H12. induction H12 as [|k2 H12 IH]; intros Hk2; [apply CurLe_refl|].
      eapply CurLe_trans; [apply IH; lia|]. apply HfStep. lia. }
    assert (HfLt : ∀ k1 k2, k1 < k2 → k2 ≤ p → cur_idx (f k1) < cur_idx (f k2)).
    { intros k1 k2 H12. induction H12 as [|k2 H12 IH]; intros Hk2; [apply HfStep; lia|].
      pose proof (proj2 (HfStep k2 ltac:(lia))). pose proof (IH ltac:(lia)). lia. }
    exists (VNode r kids), f. split_and!.
    - done.
    - rewrite Hk, Hco, Hout. done.
    - done.
    - exact Hlen.
    - intros a. cbn [reads]. rewrite elem_of_union, elem_of_singleton, elem_of_union_list, Hpos, Hi.
      apply or_iff_compat_l. split.
      + intros (X & HX & Ha). apply elem_of_list_In, in_map_iff in HX as (k & <- & Hk').
        exists k. split; [by apply elem_of_list_In|done].
      + intros (k & Hk' & Ha). exists (reads k). split; [|done].
        apply elem_of_list_In, in_map_iff. exists k. split; [done|by apply elem_of_list_In].
    - intros k Hk'. apply elem_of_list_lookup_1 in Hk' as [idx Hidx].
      assert (Hidx' : idx < m + p) by (rewrite <-Hlen; by eapply lookup_lt_Some).
      destruct (decide (idx < m)) as [Hlt|Hge].
      + left. exists (S idx). split_and!; [lia|lia|by replace (S idx - 1) with idx by lia].
      + right. destruct (lookup_lt_is_Some_2 Ls' (idx - m)) as [a Ha]; [lia|].
        exists (idx - m), a. split; [done|]. by replace (m + (idx - m)) with idx by lia.
    - exact HfacX.
    - exact HselfX.
    - rewrite <-Hd0, Hf0. eapply CurLe_trans; [apply (HdLe m); lia|apply CurLe_tag_next].
    - exact HfLe.
    - exact HfLt.
    - intros Hp0. destruct (Hend0 Hp0) as (am & dm & Ham & Hdm & Hdo). exists am, dm. split_and!; [done|done|].
      rewrite Hout, Hp0 in Hdo. exact Hdo.
    - intros Hm0. rewrite Hf0, Hm0, Hd0. done.
  Qed.

  (** A [K_J] member's derivation over [S] is its only one over [S⁺]
      (lem:vwf-fun (1), at the member's own resolution and position type). *)
  Lemma cov_ident x kx c τx c' :
    MRes DD Θ M x c → TyAt DD Θ (loc_pos x) τx → Valid DD St kx → vconcl kx = VJ (loc_pos x) c τx c' →
    ∀ tr' c0 τ' c0', MRes DD Θ M x c0 → TyAt DD Θ (loc_pos x) τ' → Valid DD Sp tr' →
      vconcl tr' = VJ (loc_pos x) c0 τ' c0' → tr' = kx.
  Proof.
    intros Hcx HTx Hkx Hkc tr' c0 τ' c0' Hc0 HT' Hv' Hk'.
    rewrite (MRes_functional _ _ _ _ (proj2 HM) Hc0 Hcx), (TyAt_functional _ _ _ HT' HTx) in Hk'.
    assert (Hkx' : Valid DD Sp kx) by (eapply Valid_extend; [exact cov_ext|exact cov_wo|exact Hkx]).
    by destruct (lem_vwf_fun_functional _ _ _ _ _ _ _ _ Hwf cov_wo Hv' Hk' Hkx' Hkc) as [_ ->].
  Qed.

  (** ** The destination over [S⁺] *)

  (** Its traversal from [⟨i⟩ CF] at the type [ρ] carries, its unique end
      cursor, and no traversal from that cursor over [S], whose [ρ[i]] is
      unwritten. *)
  Theorem cov_dest_vwf :
    ∃ fe, VWF DD Sp ρ (CMk i CF) τ fe ∧ EndOf DD Θ Sp M l fe ∧ (∀ ce, EndOf DD Θ Sp M l ce ↔ ce = fe) ∧
      ∀ τ' c', ¬ VWF DD St ρ (CMk i CF) τ' c'.
  Proof.
    destruct cov_facts as (tr & f & Hv & Hk & _).
    assert (Hvwf : VWF DD Sp ρ (CMk i CF) τ (f p)) by (apply VWF_iff_tree; by exists tr).
    assert (He : EndOf DD Θ Sp M l (f p)) by (exists (CMk i CF), τ; split_and!; [done|apply cov_TyAt|done]).
    exists (f p). split_and!; [done|done| |].
    - intros ce. split; [|by intros ->]. intros Hce.
      eapply EndOf_functional; [exact Hwf|exact (proj2 HM)|exact Hce|exact He].
    - intros τ' c' Hv'. destruct (vwf_inv_data _ _ _ _ _ Hv') as (K' & _ & _ & _ & _ & [_ Hlk] & _).
      apply cov_fresh. exact (Lookup_addrs _ _ _ _ Hlk).
  Qed.

  (** The chain-walk tree's children are [K_J]'s members' derivations: the
      [j]-th factored child starts at [d_{j-1}↓(K,j)], which is
      [M(l)↓(K,j)] (the threading [d_j = d_{j-1}[(K,j) := g_j]] changes
      only earlier keys), the resolution of [L^{ρ.(K,j)}], at that position
      and its type; the [k]-th self-recursive child (from [0]) at [f_k],
      which is [M(L'^ρ_k)], at [ρ] and [τ]. Each child is valid over [S],
      and every valid derivation over [S⁺] of the member's traversal is
      that child. *)
  Theorem cov_dest_children :
    ∃ tr, Valid DD Sp tr ∧ vconcl tr = VJ ρ (CMk i CF) τ (vj_out (vconcl tr)) ∧ ¬ Valid DD St tr ∧
      length (vt_kids tr) = m + p ∧
      (∀ jj, 1 ≤ jj → jj ≤ m → ∃ kj cj τj cj',
         vt_kids tr !! (jj - 1) = Some kj ∧ Valid DD St kj ∧ proj (CMk i CF) [MkKey K jj] = Some cj ∧
         (∃ dj, vi_d (vt_inst tr) !! (jj - 1) = Some dj ∧ proj dj [MkKey K jj] = Some cj) ∧
         MRes DD Θ M (xf jj) cj ∧ TyAt DD Θ (loc_pos (xf jj)) τj ∧ vconcl kj = VJ (loc_pos (xf jj)) cj τj cj' ∧
         ∀ tr' c0 τ' c0', MRes DD Θ M (xf jj) c0 → TyAt DD Θ (loc_pos (xf jj)) τ' → Valid DD Sp tr' →
           vconcl tr' = VJ (loc_pos (xf jj)) c0 τ' c0' → tr' = kj) ∧
      (∀ kk a, Ls' !! kk = Some a → ∃ sk c c',
         vt_kids tr !! (m + kk) = Some sk ∧ Valid DD St sk ∧ vi_f (vt_inst tr) !! kk = Some c ∧
         MRes DD Θ M (MkLoc a ρ) c ∧ vconcl sk = VJ ρ c τ c' ∧
         ∀ tr' c0 τ' c0', MRes DD Θ M (MkLoc a ρ) c0 → TyAt DD Θ ρ τ' → Valid DD Sp tr' →
           vconcl tr' = VJ ρ c0 τ' c0' → tr' = sk).
  Proof.
    destruct cov_facts as (tr & f & Hv & Hk & Hnv & Hlen & _ & _ & Hfac & Hself & _).
    exists tr. split_and!; [done|by rewrite Hk|done|done| |].
    - intros jj H1 H2.
      destruct (Hfac jj H1 H2) as (kj & cj & τj & gj & Hkj & Hkjv & Hkc & HCFj & Hxr & _ & _ & HTj & _ & Hdj).
      exists kj, cj, τj, gj. split_and!; [done|done| | |done|done|done|].
      + rewrite proj_single. exact HCFj.
      + destruct Hdj as (dj & Hdj & Hdjc). exists dj. split; [done|]. by rewrite proj_single.
      + exact (cov_ident (xf jj) kj cj τj gj Hxr HTj Hkjv Hkc).
    - intros kk a Ha. destruct (Hself kk a Ha) as (sk & Hsk & Hskv & Hskc & Hres & Hvf).
      exists sk, (f kk), (f (S kk)). split_and!; [done|done|done|done|done|].
      exact (cov_ident (MkLoc a ρ) sk (f kk) τ (f (S kk)) Hres cov_TyAt Hskv Hskc).
  Qed.

  (** The read-set equation: over [S⁺] the destination has one read set
      [X0], its root cell together with the read sets of [K_J]'s members,
      each over [S] (equivalently [S⁺], by [cov_member_extend]). *)
  Theorem cov_dest_reads :
    ∃ X0, (∀ X, MemberReads DD Θ Sp M l X ↔ X = X0) ∧
      ∀ a, a ∈ X0 ↔ a = MkAddr ρ i ∨ ∃ x Y, KJ x ∧ MemberReads DD Θ St M x Y ∧ a ∈ Y.
  Proof.
    destruct cov_facts as (tr & f & Hv & Hk & Hnv & Hlen & Hreads & Hcls & Hfac & Hself & _).
    exists (reads tr). split.
    - intros X. split.
      + intros (c & τ' & c' & tr' & Hc' & HT' & Hv' & Hk' & ->). f_equal.
        rewrite (MRes_functional _ _ _ _ (proj2 HM) Hc' Hc), (TyAt_functional _ _ _ HT' cov_TyAt) in Hk'.
        by destruct (lem_vwf_fun_functional _ _ _ _ _ _ _ _ Hwf cov_wo Hv' Hk' Hv Hk) as [_ ->].
      + intros ->. exists (CMk i CF), τ, (f p), tr. split_and!; [done|apply cov_TyAt|done|done|done].
    - intros a. rewrite Hreads. apply or_iff_compat_l. split.
      + intros (k & Hk' & Ha). destruct (Hcls k Hk') as [(jj & H1 & H2 & Hj)|(kk & a' & Ha' & Hj)].
        * destruct (Hfac jj H1 H2) as (kj & cj & τj & gj & Hkj & Hkjv & Hkc & _ & Hxr & _ & _ & HTj & _).
          rewrite Hj in Hkj. injection Hkj as <-.
          exists (xf jj), (reads k). split_and!; [left; by exists jj| |done].
          exists cj, τj, gj, k. split_and!; [exact Hxr|exact HTj|done|exact Hkc|done].
        * destruct (Hself kk a' Ha') as (sk & Hsk & Hskv & Hskc & Hres & _).
          rewrite Hj in Hsk. injection Hsk as <-.
          exists (MkLoc a' ρ), (reads k). split_and!; [| |done].
          -- right. exists a'. split; [by eapply elem_of_list_lookup_2|done].
          -- exists (f kk), τ, (f (S kk)), k. split_and!; [done|apply cov_TyAt|done|done|done].
      + intros (x & Y & Hx & HY & Ha). destruct Hx as [(jj & H1 & H2 & ->)|(a' & Ha' & ->)].
        * destruct (Hfac jj H1 H2) as (kj & cj & τj & gj & Hkj & Hkjv & Hkc & _ & Hxr & _ & _ & HTj & _).
          assert (Y = reads kj) as ->.
          { eapply MemberReads_functional; [exact Hwf|exact (proj2 HM)|exact HY|].
            exists cj, τj, gj, kj. split_and!; [exact Hxr|exact HTj|done|exact Hkc|done]. }
          exists kj. split; [by eapply elem_of_list_lookup_2|done].
        * apply elem_of_list_lookup_1 in Ha' as [kk Ha'].
          destruct (Hself kk a' Ha') as (sk & Hsk & Hskv & Hskc & Hres & _).
          assert (Y = reads sk) as ->.
          { eapply MemberReads_functional; [exact Hwf|exact (proj2 HM)|exact HY|].
            exists (f kk), τ, (f (S kk)), sk. split_and!; [done|apply cov_TyAt|done|done|done]. }
          exists sk. split; [by eapply elem_of_list_lookup_2|done].
  Qed.

  (** [K_J]'s members are pairwise distinct as locations: the factored
      ones stand at the distinct positions [ρ.(K,j)], the self-recursive
      ones at [ρ], and these resolve to [f_0, …, f_{p-1}], strictly
      increasing at the root (lem:vwf-forward), so their atoms differ. The
      statement is about the members, not the cells they resolve to: two
      names resolving to one cursor would still be two members. *)
  Theorem cov_consumed_NoDup : NoDup (cov_consumed_list K l m Ls').
  Proof.
    destruct cov_facts as (tr & f & _ & _ & _ & _ & _ & _ & _ & Hself & _ & _ & HfLt & _).
    unfold cov_consumed_list. apply NoDup_app. split_and!.
    - apply NoDup_fmap_2_strong; [|apply NoDup_seq]. intros j1 j2 _ _ Heq.
      apply (f_equal (λ x, pos_path (loc_pos x))) in Heq. simpl in Heq.
      apply app_inv_head in Heq. by injection Heq.
    - intros x (jj & -> & _)%elem_of_list_fmap (a & Heq & _)%elem_of_list_fmap.
      apply (f_equal (λ x, length (pos_path (loc_pos x)))) in Heq. simpl in Heq.
      rewrite length_app in Heq. simpl in Heq. lia.
    - apply NoDup_fmap_2_strong; [intros a1 a2 _ _ Heq; by injection Heq|].
      apply NoDup_alt. intros k1 k2 a Hk1 Hk2.
      destruct (Hself k1 a Hk1) as (_ & _ & _ & _ & Hr1 & _). destruct (Hself k2 a Hk2) as (_ & _ & _ & _ & Hr2 & _).
      pose proof (MRes_functional _ _ _ _ (proj2 HM) Hr1 Hr2) as Hf.
      pose proof (proj2 (proj2 cov_counts)) as HLs'.
      assert (Hk1p : k1 < p) by (rewrite <-HLs'; by eapply lookup_lt_Some).
      assert (Hk2p : k2 < p) by (rewrite <-HLs'; by eapply lookup_lt_Some).
      destruct (Nat.lt_trichotomy k1 k2) as [Hlt|[?|Hlt]]; [|done|].
      + pose proof (HfLt k1 k2 Hlt ltac:(lia)) as H. rewrite Hf in H. lia.
      + pose proof (HfLt k2 k1 Hlt ltac:(lia)) as H. rewrite Hf in H. lia.
  Qed.

  Lemma cov_consumed_list_KJ x : x ∈ cov_consumed_list K l m Ls' ↔ KJ x.
  Proof. apply cov_consumed_list_spec. Qed.

  (** ** Item 1 *)

  (** A retained member keeps its walk; the destination's root cell is the
      appended one, its traversal [cov_dest_vwf]'s. *)
  Theorem lem_cover_datacon_walk : ClaimsWalk DD Θ Sp M U'.
  Proof.
    intros x Hx. apply cov_U' in Hx as [[HxU _]| ->].
    - exact (cov_walk_extend St Sp M U cov_ext cov_wo Hwalk x HxU).
    - destruct cov_dest_vwf as (fe & Hvwf & _). exists (CMk i CF). split_and!; [done| |].
      + apply dc_append_written. right. split; reflexivity.
      + exists τ, fe. split; [apply cov_TyAt|done].
  Qed.

  (** ** Item 2 *)

  (** Every written cell of [S⁺] is bracketed by a member of [U'], with no
      [AllocPos] premise: the appended cell by the destination at [ε]; an
      old cell by the member swf:claims-cover gives over [S] where it is
      retained, and otherwise by the destination, at [(K,j).π''] for the
      [j]-th factored member (projection composes; [f_0] carries [g_j] at
      [(K,j)] and [f_0 ≤ f_p]) and at [π''] for a self-recursive member
      [L'^ρ_k] ([M(l) ≤ f_k] and [f_{k+1} ≤ f_p], lem:vwf-forward). *)
  Theorem lem_cover_datacon_cover_all : ClaimsCover DD Θ St M U →
    ∀ ρ' n, MkAddr ρ' n ∈ addrs Sp → cov_Bracketed DD Θ Sp M U' ρ' n.
  Proof.
    intros Hcov ρ' n Hn. unfold cov_Bracketed.
    destruct cov_facts as (tr & f & Hv & Hk & _ & _ & _ & _ & Hfac & Hself & Hle0 & Hle & _).
    assert (He : EndOf DD Θ Sp M l (f p)).
    { exists (CMk i CF), τ. split_and!; [done|apply cov_TyAt|]. apply VWF_iff_tree. by exists tr. }
    apply dc_append_addrs in Hn as [Hold|Hnew].
    - (* an old cell *)
      assert (Hal : AllocPos DD Θ M ρ').
      { destruct Hwl as [Hw _]. apply elem_of_addrs in Hold as [K' HK']. exact (Hw _ HK'). }
      destruct (Hcov ρ' n Hal ltac:(by apply written_at_spec))
        as (lw & π' & τw & cw & cew & k1 & k2 & HlwU & HTw & Hπ' & Hρ' & Hcw & Hew & Hk1 & Hk2 & Hb).
      destruct (cov_consumed_dec K l m Ls' lw) as [Hcons|Hncons].
      + destruct Hcons as [(jj & H1 & H2 & ->)|(a & Ha & ->)].
        * (* the [jj]-th factored member *)
          destruct (Hfac jj H1 H2) as (kj & cj & τj & gj & _ & Hkjv & Hkc & HCFj & Hxr & HIF & HTF & HTj & Hf0j & _).
          assert (cw = cj) as -> by exact (MRes_functional _ _ _ _ (proj2 HM) Hcw Hxr).
          assert (τw = τj) as -> by exact (TyAt_functional _ _ _ HTw HTj).
          assert (cew = gj) as ->.
          { eapply EndOf_functional; [exact Hwf|exact (proj2 HM)|exact Hew|].
            exists cj, τj. split_and!; [exact Hxr|exact HTj|]. apply VWF_iff_tree. by exists kj. }
          destruct (CurLe_at (f 0) (f p) (MkKey K jj :: π') k2) as (k2' & Hk2' & H22).
          { apply Hle; lia. }
          { rewrite (cov_root_at_cons _ _ _ _ Hf0j). exact Hk2. }
          exists l, (MkKey K jj :: π'), τ, (CMk i CF), (f p), k1, k2'. split_and!.
          -- exact cov_dest_U'.
          -- exact cov_TyAt.
          -- econstructor; [exact HIF|exact HTF|exact Hπ'].
          -- rewrite Hρ'. unfold Below. cbn [loc_pos]. by rewrite pos_extend_app.
          -- exact Hc.
          -- exact He.
          -- rewrite (cov_root_at_cons (CMk i CF) _ _ _ HCFj). exact Hk1.
          -- exact Hk2'.
          -- lia.
          -- lia.
        * (* a self-recursive member *)
          apply elem_of_list_lookup_1 in Ha as [kk Ha].
          destruct (Hself kk a Ha) as (sk & _ & Hskv & Hskc & Hres & _).
          pose proof (proj2 (proj2 cov_counts)) as HLs'.
          assert (Hkk : kk < p) by (rewrite <-HLs'; by eapply lookup_lt_Some).
          assert (cw = f kk) as -> by exact (MRes_functional _ _ _ _ (proj2 HM) Hcw Hres).
          assert (τw = τ) as -> by exact (TyAt_functional _ _ _ HTw cov_TyAt).
          assert (cew = f (S kk)) as ->.
          { eapply EndOf_functional; [exact Hwf|exact (proj2 HM)|exact Hew|].
            exists (f kk), τ. split_and!; [exact Hres|exact cov_TyAt|]. apply VWF_iff_tree. by exists sk. }
          destruct (cov_CurLe_back (CMk i CF) (f kk) π' k1) as (k1' & Hk1' & H11).
          { eapply CurLe_trans; [exact Hle0|apply Hle; lia]. }
          { exact Hk1. }
          destruct (CurLe_at (f (S kk)) (f p) π' k2) as (k2' & Hk2' & H22).
          { apply Hle; lia. }
          { exact Hk2. }
          exists l, π', τ, (CMk i CF), (f p), k1', k2'.
          split_and!; [exact cov_dest_U'|exact cov_TyAt|exact Hπ'|exact Hρ'|exact Hc|exact He|exact Hk1'|exact Hk2'|
            lia|lia].
      + (* a retained member *)
        exists lw, π', τw, cw, cew, k1, k2. split_and!; try done; try lia.
        * apply cov_U'. left. by split.
        * eapply cov_EndOf_extend; [exact cov_ext|exact cov_wo|exact Hew].
    - (* the appended cell *)
      injection Hnew as -> ->.
      destruct (Valid_curle _ _ Hv) as [_ Hlt]. rewrite Hk in Hlt. cbn [vj_in vj_out cur_idx] in Hlt.
      exists l, [], τ, (CMk i CF), (f p), i, (cur_idx (f p)).
      split_and!; [exact cov_dest_U'|exact cov_TyAt|constructor| |exact Hc|exact He|done|done|lia|lia].
      unfold Below. by rewrite pos_extend_nil.
  Qed.

  Theorem lem_cover_datacon_cover : ClaimsCover DD Θ St M U → ClaimsCover DD Θ Sp M U'.
  Proof.
    intros Hcov. apply cov_ClaimsCover_iff. intros ρ' n _ Hn.
    apply (lem_cover_datacon_cover_all Hcov). by apply written_at_spec.
  Qed.

  (** ** Item 3 *)

  (** The destination against a retained member [x]: [x ∉ K_J], so input
      disjointness separates [x]'s read set from each [K_J] member's; and
      [ρ[i]] lies outside it, every cell [x] reads being written in [S]. *)
  Lemma cov_dest_disjoint x X Xd : ClaimsDisjoint DD Θ St M U → x ∈ U → ¬ KJ x →
    MemberReads DD Θ Sp M x X → MemberReads DD Θ Sp M l Xd → Xd ∩ X = ∅.
  Proof.
    intros Hdis HxU Hnx HX HXd.
    destruct (cov_member_extend St Sp M U x Hwf (proj2 HM) cov_ext cov_wo Hwalk HxU)
      as (cx & τx & cx' & tx & _ & _ & Htx & _ & _ & _ & _ & HrS & HrSp).
    apply HrSp in HX as ->.
    destruct cov_dest_reads as (X0 & HX0 & Ha0). apply HX0 in HXd as ->.
    apply set_eq. intros a. rewrite elem_of_intersection. split; [|set_solver]. intros [Ha Hax]. exfalso.
    apply Ha0 in Ha as [->|(y & Y & Hy & HY & HaY)].
    - apply cov_fresh. by eapply reads_in_addrs.
    - assert (Hne : y ≠ x) by (intros ->; exact (Hnx Hy)).
      assert (Hd : Y ∩ reads tx = ∅).
      { pose proof (dc_consumed_U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cov_rule y Hy) as HyU.
        eapply (Hdis y x); [exact HyU|exact HxU|exact Hne|exact HY|]. by apply HrS. }
      assert (Hin : a ∈ Y ∩ reads tx) by set_solver. rewrite Hd in Hin. set_solver.
  Qed.

  (** Two retained members are separated by input disjointness, transport
      moving neither read set; the destination against a retained member by
      [cov_dest_disjoint]. *)
  Theorem lem_cover_datacon_disjoint : ClaimsDisjoint DD Θ St M U → ClaimsDisjoint DD Θ Sp M U'.
  Proof.
    intros Hdis l1 l2 X1 X2 H1 H2 Hne HX1 HX2.
    apply cov_U' in H1 as [[H1U H1n]| ->]; apply cov_U' in H2 as [[H2U H2n]| ->].
    - destruct (cov_member_extend St Sp M U l1 Hwf (proj2 HM) cov_ext cov_wo Hwalk H1U)
        as (? & ? & ? & t1 & _ & _ & _ & _ & _ & _ & _ & HrS1 & HrSp1).
      destruct (cov_member_extend St Sp M U l2 Hwf (proj2 HM) cov_ext cov_wo Hwalk H2U)
        as (? & ? & ? & t2 & _ & _ & _ & _ & _ & _ & _ & HrS2 & HrSp2).
      apply HrSp1 in HX1 as ->. apply HrSp2 in HX2 as ->.
      eapply (Hdis l1 l2); [done|done|done|by apply HrS1|by apply HrS2].
    - rewrite intersection_comm_L. by eapply cov_dest_disjoint.
    - by eapply cov_dest_disjoint.
    - exfalso. by apply Hne.
  Qed.

  (** ** The three together, at the clauses read *)

  (** lem:cover-datacon at any resolution [M(l) = ⟨i⟩ CF]: [ρ[i] ∉ addrs S]
      (derived), and the three clauses at [U'] over [S⁺], swf:claims-cover
      both as Rocq states it and unrestricted. *)
  Theorem lem_cover_datacon_core :
    ClaimsCover DD Θ St M U → ClaimsDisjoint DD Θ St M U →
    MkAddr ρ i ∉ addrs St ∧ ClaimsWalk DD Θ Sp M U' ∧ ClaimsCover DD Θ Sp M U' ∧
    (∀ ρ' n, MkAddr ρ' n ∈ addrs Sp → cov_Bracketed DD Θ Sp M U' ρ' n) ∧ ClaimsDisjoint DD Θ Sp M U'.
  Proof.
    intros Hcov Hdis. split_and!.
    - exact cov_fresh.
    - exact lem_cover_datacon_walk.
    - exact (lem_cover_datacon_cover Hcov).
    - exact (lem_cover_datacon_cover_all Hcov).
    - exact (lem_cover_datacon_disjoint Hdis).
  Qed.

  (** ** Degenerate shapes *)

  (** [p = 0]: the destination ends at [tagNext(M(L^ρ_m))]. *)
  Lemma cov_end_p0 : p = 0 →
    ∃ am dm, (L :: Ls) !! m = Some am ∧ MRes DD Θ M (MkLoc am ρ) dm ∧ EndOf DD Θ Sp M l (tag_next dm).
  Proof.
    intros Hp0. destruct cov_facts as (tr & f & Hv & Hk & _ & _ & _ & _ & _ & _ & _ & _ & _ & H0 & _).
    destruct (H0 Hp0) as (am & dm & Ham & Hdm & Hf0). exists am, dm. split_and!; [done|done|].
    exists (CMk i CF), τ. split_and!; [done|apply cov_TyAt|]. rewrite <-Hf0. apply VWF_iff_tree. exists tr.
    rewrite Hp0 in Hk. done.
  Qed.

  (** [p > 0] (every such [p], [p = 1] included): the destination
      ends where the last self-recursive member's traversal over [S] ends. *)
  Lemma cov_end_ppos : 0 < p →
    ∃ a fe, Ls' !! (p - 1) = Some a ∧ EndOf DD Θ St M (MkLoc a ρ) fe ∧ EndOf DD Θ Sp M l fe.
  Proof.
    intros Hp. destruct cov_facts as (tr & f & Hv & Hk & _ & _ & _ & _ & _ & Hself & _).
    pose proof (proj2 (proj2 cov_counts)) as HLs'.
    destruct (lookup_lt_is_Some_2 Ls' (p - 1)) as [a Ha]; [lia|].
    destruct (Hself _ _ Ha) as (sk & _ & Hskv & Hskc & Hres & _). replace (S (p - 1)) with p in Hskc by lia.
    exists a, (f p). split_and!; [done| |].
    - exists (f (p - 1)), τ. split_and!; [done|apply cov_TyAt|]. apply VWF_iff_tree. by exists sk.
    - exists (CMk i CF), τ. split_and!; [done|apply cov_TyAt|]. apply VWF_iff_tree. by exists tr.
  Qed.

  (** [m = 0]: the read set is the root cell and the self-recursive
      members' read sets. *)
  Lemma cov_reads_m0 : m = 0 → ∀ X, MemberReads DD Θ Sp M l X →
    ∀ a, a ∈ X ↔ a = MkAddr ρ i ∨ ∃ a' Y, a' ∈ Ls' ∧ MemberReads DD Θ St M (MkLoc a' ρ) Y ∧ a ∈ Y.
  Proof.
    intros Hm0 X HX a. destruct cov_dest_reads as (X0 & HX0 & Ha0). apply HX0 in HX as ->.
    rewrite Ha0. apply or_iff_compat_l. split.
    - intros (x & Y & [(jj & ? & ? & _)|(a' & Ha' & ->)] & HY & HaY); [lia|]. by exists a', Y.
    - intros (a' & Y & Ha' & HY & HaY). exists (MkLoc a' ρ), Y. split_and!; [|done|done]. right. by exists a'.
  Qed.

  (** [p = 0]: the read set is the root cell and the factored members'
      read sets. *)
  Lemma cov_reads_p0 : p = 0 → ∀ X, MemberReads DD Θ Sp M l X →
    ∀ a, a ∈ X ↔ a = MkAddr ρ i ∨ ∃ jj Y, 1 ≤ jj ∧ jj ≤ m ∧ MemberReads DD Θ St M (xf jj) Y ∧ a ∈ Y.
  Proof.
    intros Hp0 X HX a. destruct cov_dest_reads as (X0 & HX0 & Ha0). apply HX0 in HX as ->.
    pose proof (proj2 (proj2 cov_counts)) as HLs'. rewrite Hp0 in HLs'. apply nil_length_inv in HLs' as ->.
    rewrite Ha0. apply or_iff_compat_l. split.
    - intros (x & Y & [(jj & ? & ? & ->)|(a' & Ha' & _)] & HY & HaY); [by exists jj, Y|].
      by apply not_elem_of_nil in Ha'.
    - intros (jj & Y & ? & ? & HY & HaY). exists (xf jj), Y. split_and!; [|done|done]. left. by exists jj.
  Qed.

  (** [n = 0], a nullary constructor: the read set is the root cell alone,
      the end [tagNext(M(l))]. *)
  Lemma cov_dest_nullary : length τs = 0 →
    EndOf DD Θ Sp M l (tag_next (CMk i CF)) ∧ ∀ X, MemberReads DD Θ Sp M l X ↔ X = {[MkAddr ρ i]}.
  Proof.
    intros Hn0. assert (Hm0 : m = 0) by (pose proof (length_filter (λ τ', τ' ≠ τ) τs); unfold num_factored; lia).
    assert (Hp0 : p = 0) by lia.
    split.
    - destruct cov_facts as (tr & f & Hv & Hk & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hf0).
      exists (CMk i CF), τ. split_and!; [done|apply cov_TyAt|]. rewrite <-(Hf0 Hm0). apply VWF_iff_tree. exists tr.
      rewrite Hp0 in Hk. done.
    - intros X. destruct cov_dest_reads as (X0 & HX0 & Ha0). rewrite HX0.
      enough (X0 = {[MkAddr ρ i]}) as -> by done.
      pose proof (proj2 (proj2 cov_counts)) as HLs'. rewrite Hp0 in HLs'. apply nil_length_inv in HLs'.
      apply set_eq. intros a. rewrite Ha0, elem_of_singleton. split; [|by left].
      intros [->|(x & Y & [(jj & ? & ? & _)|(a' & Ha' & _)] & _)]; [done|lia|].
      rewrite HLs' in Ha'. by apply not_elem_of_nil in Ha'.
  Qed.
End cov.

(** ** lem:cover-datacon at the source's hypotheses *)

(** [J] the root of a valid derivation, [⊢data], [M] of its sort, [S] a
    write log at [AllocPos M], full [StoreWF] at [J]'s input components.
    [i] is the root index of the destination's unique resolution, and
    [ρ[i] ∉ addrs S] is derived. Of [StoreWF], swf:constraints,
    swf:nursery, swf:claims-walk, swf:claims-cover and swf:claims-disjoint
    are read. *)
Theorem lem_cover_datacon {DD : Decls} {FD : list FunDecl} (tr : rtree TLabel) Θ G Ω K l vs τ̂ Ω' S M :
  TValid DD FD tr → tconcl tr = JExp (MkEJ Θ G Ω (EData K l vs) τ̂ Ω') →
  WfDecl DD → MWF DD Θ M → WLog (AllocPos DD Θ M) S →
  StoreWF DD Θ (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) M S →
  ∃ i CF, MRes DD Θ M l (CMk i CF) ∧ (∀ c, MRes DD Θ M l c → c = CMk i CF) ∧
    MkAddr (loc_pos l) i ∉ addrs S ∧
    ClaimsWalk DD Θ (snoc S (MkAddr (loc_pos l) i) K) M (ac_U Ω') ∧
    ClaimsCover DD Θ (snoc S (MkAddr (loc_pos l) i) K) M (ac_U Ω') ∧
    (∀ ρ' n, MkAddr ρ' n ∈ addrs (snoc S (MkAddr (loc_pos l) i) K) →
       cov_Bracketed DD Θ (snoc S (MkAddr (loc_pos l) i) K) M (ac_U Ω') ρ' n) ∧
    ClaimsDisjoint DD Θ (snoc S (MkAddr (loc_pos l) i) K) M (ac_U Ω').
Proof.
  intros Hv Hc Hwf HM Hwl Hswf.
  destruct (tinv_data tr Θ G Ω K l vs τ̂ Ω' Hv Hc) as (τs & Ls & Ls' & ks & -> & Hr & _).
  destruct G as [Γ Σ C], Ω as [A N U], Ω' as [A' N' U']. cbn [tc_S tc_C ac_A ac_N ac_U] in Hswf |- *.
  destruct Hswf as (_ & Hcr & _ & Hnur & Hwalk & Hcov & Hdis & _).
  destruct (dc_dest_res _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr S M HM Hnur) as (i & CF & Hres & Huniq & _).
  destruct (lem_cover_datacon_core τs Ls Ls' Θ Γ Σ C A N U K l vs τ̂ A' N' U' ks Hv S M HM Hwf Hwl Hcr Hnur Hwalk
    i CF Hres Hcov Hdis) as (Hfr & Hw & Hcv & Hall & Hd).
  exists i, CF. split_and!; done.
Qed.
