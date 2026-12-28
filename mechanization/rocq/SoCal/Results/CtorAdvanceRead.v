(** * lem:ctor-advance-read: cells a constructor advances over are read by the values it consumes

    The Rocq counterpart of Lean's [ctor_advance_read_of] and
    [lem_ctor_advance_read] ([Results/CtorAdvanceRead.lean]).

    The setting is lem:chain-walk's, the section of [Results/ChainWalk.v]
    copied: an expression derivation [D] at [Θ], [M] of its sort ([MWF]),
    clauses swf:constraints, swf:nursery and swf:claims-walk at [D]'s own
    input components, and a T-DataConstructor node [J] of [D], at address
    [pJ], whose input components are [D]'s; with [⊢data], [S] a write log
    at [AllocPos M] and [M(L^ρ) = ⟨i⟩ CF]. Three stores play separate
    roles: the constructor's traversal is over [S⁺ = S · (ρ[i], K)]; the
    consumed members' traversals, and so their read sets, are over [S];
    the transport of lem:vwf-fun (2), inside lem:chain-walk, only carries
    the latter into the former as its children, unchanged, and here they
    are read back over [S]. [C_J] is the rule's own consumed set
    [dc_consumed K l m Ls'], read at [J]'s label.

    - [car_static]: [C_J ⊆ U] (J's input, which is [D]'s by [HUJ]), no
      member of [C_J] in [J]'s output [U'], [U' = (U − C_J) ∪ {l}], and
      [l ∉ U].
    - [car_children]: the chain-walk tree's [j]-th factored child is a
      tree over [S] from [M(L^{ρ.(K,j)})] at that position's type, its
      [k]-th self-recursive child one from [M(L'^ρ_k)] at [τ] (the thread
      [d_j = d_{j-1}[(K,j) := g_j]] keeps [d_0 = M(l)]'s entry at [(K,j)]).
    - [car_witness]: such a tree, at a member of [C_J], is that member's
      one traversal over [S], its reads are the member's read set, and
      every cell it reads is written in [S].
    - [car_defined]: both projections at a path of the type are defined,
      in order (lem:deep-extent).
    - [lem_ctor_advance_read]: the lemma, for every traversal over [S⁺]
      from [⟨i⟩ CF] at the type of [ρ] (each is the chain-walk tree, by
      lem:vwf-fun (1)).
    - [car_empty_path]: at [ε] the excluded index is the new root cell
      [ρ[i]], written in [S⁺], not in [S], so in no read set over [S].
    - Degenerate shapes: [car_nullary] ([n = 0]: no index is eligible),
      [lem_ctor_advance_read_m0] ([m = 0]: a self-recursive member reads
      it), [lem_ctor_advance_read_p0] ([p = 0]: a factored one does).
    - [lem_ctor_advance_read_root]: Lean's form, [J] the root of a valid
      derivation ([D = J]).

    Deviations and unused hypotheses.
    - The TeX's [f = f_p] is "the result cursor lem:chain-walk supplies";
      here every [VWF S⁺ ρ ⟨i⟩CF τ' f] with [TyAt Θ ρ τ'] is accepted and
      shown to be that one. The interval [c(π_x) ≤ n < f(π_x)] is read
      through [root_at] with both sides given; [car_defined] shows they
      are defined at every path of the type.
    - The TeX identifies a child with its member's traversal through
      lem:vwf-fun (2) reproducing the tree; here the child is already a
      tree over [S] from the member's resolution at its type
      ([ChainTree]), and lem:vwf-fun (1) over [S]
      ([MemberReads_tree_unique]) makes it the member's one traversal.
    - The read set is read pointwise: the witness is a tree [t_lc] valid
      over [S] from [M(lc)] at [lc]'s type, with the cell in [reads t_lc];
      [MemberReads] at [reads t_lc] and, by functionality, at every read
      set of [lc].
    - Of the store clauses only swf:constraints, swf:nursery and
      swf:claims-walk are read (through lem:chain-walk, and swf:nursery
      with swf:claims-walk for [l ∉ U]); [⊢data] is used by
      lem:vwf-fun (1) and [TypeOfField]. [args] is the label's only, and
      [HAJ] is read by lem:chain-walk alone. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Store Results.Store Syntax Envs Results.Envs
  Resolve Results.Resolve Traversal Results.Traversal Results.VWFMeta Deriv Typing Alloc Results.Alloc
  Results.ReadAddress Results.DeepExtent Results.ChainWalk Results.DCStep Results.Inversion.

(** T-DataConstructor's consumed set at its own components: [C_J ⊆ U] and
    [U' = (U − C_J) ∪ {l}]. *)
Lemma car_rule_U {DD : Decls} τs Ls Ls' Θ G Ω K l args t Ω' :
  Rule_Data DD τs Ls Ls' (MkEJ Θ G Ω (EData K l args) t Ω') →
  (∀ x, dc_consumed K l (num_factored τs (lty_ty t)) Ls' x → x ∈ ac_U Ω) ∧
  (∀ x, x ∈ ac_U Ω' ↔ (x ∈ ac_U Ω ∧ ¬ dc_consumed K l (num_factored τs (lty_ty t)) Ls' x) ∨ x = l).
Proof.
  destruct G as [Γ Σ C], Ω as [A N U], Ω' as [A' N' U']. cbn [ac_U]. intros Hr. split.
  - exact (dc_consumed_U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr).
  - exact (dc_U' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr).
Qed.

Lemma car_loc_eta l : MkLoc (loc_atom l) (MkPos (pos_region (loc_pos l)) (pos_path (loc_pos l))) = l.
Proof. by destruct l as [? []]. Qed.

Section car.
  Context {DD : Decls} {FD : list FunDecl}.
  (** The derivation [D] and the runtime state (lem:chain-walk's). *)
  Context (D : rtree TLabel) (Θ : Theta) (G : TyCtx) (Ω : AlCtx) (e : Expr) (τ̂ : LTy) (Ω' : AlCtx).
  Context (HvD : TValid DD FD D) (HcD : tconcl D = JExp (MkEJ Θ G Ω e τ̂ Ω')).
  Context (St : Store) (M : MEnv) (HM : MWF DD Θ M)
    (Hcr : CReal DD Θ St (tc_C G) M) (Hnur : Nursery DD Θ St M (ac_N Ω)) (Hwalk : ClaimsWalk DD Θ St M (ac_U Ω)).
  (** The T-DataConstructor node [J] at [pJ], its inputs [D]'s. *)
  Context (pJ : NodeAddr) (τs : list Ty) (Ls Ls' : list Atom) (ΘJ : Theta) (GJ : TyCtx) (ΩJ : AlCtx)
    (K : Con) (l : Loc) (args : list Val) (t : LTy) (ΩJ' : AlCtx).
  Context (HJ : label_at D pJ = Some (MkTLabel (RData τs Ls Ls') (JExp (MkEJ ΘJ GJ ΩJ (EData K l args) t ΩJ'))))
    (HCJ : tc_C GJ = tc_C G) (HAJ : AEnvEq (ac_A ΩJ) (ac_A Ω)) (HNJ : ac_N ΩJ = ac_N Ω) (HUJ : ac_U ΩJ = ac_U Ω).
  (** [⊢data], the write log, and the destination's resolution. *)
  Context (Hwf : WfDecl DD) (Hwl : WLog (AllocPos DD Θ M) St) (i : nat) (CF : gmap Key cursor)
    (Hc : MRes DD Θ M l (CMk i CF)).

  Local Notation ρ := (loc_pos l).
  Local Notation L := (loc_atom l).
  Local Notation τ := (lty_ty t).
  Local Notation m := (num_factored τs (lty_ty t)).
  Local Notation p := (length τs - num_factored τs (lty_ty t)).
  Local Notation Sp := (snoc St (MkAddr (loc_pos l) i) K).
  Local Notation CJ := (dc_consumed K l (num_factored τs (lty_ty t)) Ls').
  (** The [j]-th factored member [L^{ρ.(K,j)}]. *)
  Local Notation xf jj := (MkLoc (loc_atom l) (pos_extend (loc_pos l) [MkKey K jj])).

  (** lem:chain-walk at [J]. *)
  Lemma car_cw :
    TyAt DD Θ ρ τ ∧ i ∉ written_at St ρ ∧ AllocPos DD Θ M ρ ∧ WLog (AllocPos DD Θ M) Sp ∧
    Extends St Sp ∧ Stamp Sp (MkAddr ρ i) (cells St) ∧
    ∃ c tr, VWF DD Sp ρ (CMk i CF) τ c ∧ Valid DD Sp tr ∧ vconcl tr = VJ ρ (CMk i CF) τ c ∧
      ¬ Valid DD St tr ∧ ChainTree DD Θ M St ρ i CF τ K τs L Ls Ls' tr.
  Proof.
    exact (lem_chain_walk D Θ G Ω e τ̂ Ω' HvD HcD St M HM Hcr Hnur Hwalk pJ τs Ls Ls' ΘJ GJ ΩJ K l args t ΩJ'
      HJ HCJ HAJ HNJ HUJ i CF Hwl Hc).
  Qed.

  Lemma car_counts : InCtors DD τ K τs ∧ TyAt DD Θ ρ τ ∧ length Ls' = p.
  Proof.
    destruct (cw_facts D Θ G Ω e τ̂ Ω' HvD HcD St M Hnur pJ τs Ls Ls' ΘJ GJ ΩJ K l args t ΩJ' HJ HCJ HAJ HNJ HUJ)
      as (HK & HT & _ & HLs' & _).
    split_and!; assumption.
  Qed.

  (** [C_J] against [J]'s input [U] (= [D]'s) and output [U']. *)
  Lemma car_static :
    (∀ x, CJ x → x ∈ ac_U Ω) ∧ (∀ x, CJ x → x ∉ ac_U ΩJ') ∧
    (∀ x, x ∈ ac_U ΩJ' ↔ (x ∈ ac_U Ω ∧ ¬ CJ x) ∨ x = l) ∧ l ∉ ac_U Ω.
  Proof.
    destruct (car_rule_U _ _ _ _ _ _ _ _ _ _ _ (cw_rule D HvD pJ τs Ls Ls' ΘJ GJ ΩJ K l args t ΩJ' HJ)) as [HU HU'].
    rewrite HUJ in HU, HU'.
    assert (Hl : l ∉ ac_U Ω).
    { eapply Nursery_ClaimsWalk_disjoint; [exact (proj2 HM)|exact Hnur|exact Hwalk|].
      exact (cw_dest D Ω HvD pJ τs Ls Ls' ΘJ GJ ΩJ K l args t ΩJ' HJ HNJ). }
    split_and!; [exact HU| |exact HU'|exact Hl].
    intros x Hx Hx'. apply HU' in Hx' as [[_ Hn]| ->]; [exact (Hn Hx)|]. exact (Hl (HU l Hx)).
  Qed.

  (** The chain-walk tree's children, each a tree over [S] from its
      member's resolution at its member's type. *)
  Lemma car_children tr :
    Valid DD Sp tr → ChainTree DD Θ M St ρ i CF τ K τs L Ls Ls' tr →
    vi_pos (vt_inst tr) = ρ ∧ vi_i (vt_inst tr) = i ∧ vi_con (vt_inst tr) = K ∧ vi_m (vt_inst tr) = m ∧
    length (vt_kids tr) = m + p ∧
    (∀ jj, 1 ≤ jj → jj ≤ m → ∃ kj cj τj gj, vt_kids tr !! (jj - 1) = Some kj ∧ Valid DD St kj ∧
       vconcl kj = VJ (pos_extend ρ [MkKey K jj]) cj τj gj ∧ MRes DD Θ M (xf jj) cj ∧
       TyAt DD Θ (pos_extend ρ [MkKey K jj]) τj) ∧
    (∀ kk a, Ls' !! kk = Some a → ∃ sk ck ck', vt_kids tr !! (m + kk) = Some sk ∧ Valid DD St sk ∧
       vconcl sk = VJ ρ ck τ ck' ∧ MRes DD Θ M (MkLoc a ρ) ck).
  Proof.
    intros Hv Htr. destruct car_counts as (HK & HT & HLs').
    destruct HM as [Hkt Hu].
    destruct tr as [r kids].
    destruct (node_view _ _ _ Hv) as (d & g & f & τf & cj & Hok & Hlen & Hd0 & Hfac & Hf0 & Hself & Hout).
    destruct Htr as (Hpos & Hi & HCF & Hty & Hcon & Hflds & _ & Hm & Hp & _ & _ & _ & Hfres &
      (facs & selfs & Hkids & Hlf & Hls & Hfv & Hsv) & _ & _).
    cbn [vt_inst vt_kids] in *.
    (* the children are valid over [S], by the chain walk *)
    assert (HkSt : ∀ k, k ∈ kids → Valid DD St k).
    { intros k Hk'. rewrite Hkids in Hk'. apply elem_of_app in Hk' as [Hk'|Hk'];
        apply elem_of_list_lookup_1 in Hk' as [j Hj]; [exact (proj1 (Hfv j _ Hj))|exact (proj1 (Hsv j _ Hj))]. }
    assert (Hcur : IsCursor DD τ (CMk i CF)).
    { pose proof (io_in_sort _ _ _ Hok) as H. unfold vi_in in H. by rewrite Hi, HCF, Hty in H. }
    rewrite ?Hm, ?Hp, ?Hcon, ?Hpos, ?Hty, ?Hflds in Hfac.
    rewrite ?Hm, ?Hp, ?Hcon, ?Hpos, ?Hty in Hself.
    rewrite ?Hm, ?Hp in Hlen.
    unfold vi_in in Hd0. rewrite Hi, HCF in Hd0.
    (* the factored thread keeps [d_0]'s entry at [(K,j)] until step [j] *)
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
    split_and!; [exact Hpos|exact Hi|exact Hcon|exact Hm|exact Hlen| |].
    - (* a factored child: [M(l)↓(K,jj)] resolves [L^{ρ.(K,jj)}] *)
      intros jj H1 H2. destruct (Hfac jj H1 H2) as (kj & Hkj & _ & Hkc & Hτj & _ & _).
      assert (HIF : InFac DD τ (MkKey K jj)).
      { apply (IsCursor_dom _ _ _ Hcur). cbn [cur_sub]. rewrite (HCFj jj H1 H2). by eexists. }
      assert (HTF : TypeOfField DD K jj (τf jj)).
      { destruct (TypeOfField_exists τ K τs jj (wf_names_unique _ Hwf) HK H1 ltac:(lia)) as (τ' & HTF & Hτ').
        rewrite Hτj in Hτ'. by injection Hτ' as ->. }
      destruct HT as (τR & HR & HTR).
      assert (HTj : TypeAt DD τ [MkKey K jj] (τf jj)) by (econstructor; [exact HIF|exact HTF|constructor]).
      destruct (MRes_proj M L (pos_region ρ) (pos_path ρ) (CMk i CF) τR τ [MkKey K jj] Hkt
        ltac:(by rewrite car_loc_eta) HR HTR (TypeAt_PathOf _ _ _ HTj)) as (c2 & Hc2 & Hr2).
      rewrite proj_single in Hc2. cbn [cur_sub] in Hc2. rewrite (HCFj jj H1 H2) in Hc2. injection Hc2 as <-.
      exists kj, (cj jj), (τf jj), (g jj).
      split_and!; [exact Hkj|by apply HkSt; eapply elem_of_list_lookup_2|exact Hkc|exact Hr2|].
      exists τR. split; [exact HR|]. exact (TypeAt_app _ _ _ _ _ HTR HTj).
    - (* a self-recursive child: it starts at [f_kk = M(L'^ρ_kk)] *)
      intros kk a Ha. assert (Hkk : kk < p) by (rewrite <-HLs'; by eapply lookup_lt_Some).
      destruct (Hself (S kk) ltac:(lia) ltac:(lia)) as (sk & Hsk & _ & Hskc).
      replace (S kk - 1) with kk in Hsk, Hskc by lia.
      destruct (Hfres kk a Ha) as (fk & Hfk & Hfkr).
      assert (Hsel : selfs !! kk = Some sk).
      { rewrite Hkids, lookup_app_r in Hsk by lia. rewrite Hlf in Hsk. by replace (m + kk - m) with kk in Hsk by lia. }
      destruct (Hsv kk sk Hsel) as [_ Hsp]. apply self_premise_Some in Hsp as (fk' & fk1 & Hfk' & _ & Hsc).
      rewrite Hfk in Hfk'. injection Hfk' as <-. rewrite Hskc in Hsc.
      assert (Hfe : f kk = fk) by (by injection Hsc). rewrite <-Hfe in Hfkr.
      exists sk, (f kk), (f (S kk)).
      split_and!; [exact Hsk|by apply HkSt; eapply elem_of_list_lookup_2|exact Hskc|exact Hfkr].
  Qed.

  (** A tree over [S] from a [C_J] member's resolution at its type is that
      member's one traversal over [S] (lem:vwf-fun (1)); its reads are the
      member's read set, and each is written in [S]. *)
  Lemma car_witness lc clc τlc elc tlc a :
    CJ lc → MRes DD Θ M lc clc → TyAt DD Θ (loc_pos lc) τlc → Valid DD St tlc →
    vconcl tlc = VJ (loc_pos lc) clc τlc elc → a ∈ reads tlc →
    CJ lc ∧ lc ∈ ac_U Ω ∧ lc ∉ ac_U ΩJ' ∧
    MRes DD Θ M lc clc ∧ TyAt DD Θ (loc_pos lc) τlc ∧ Valid DD St tlc ∧
    vconcl tlc = VJ (loc_pos lc) clc τlc elc ∧ a ∈ reads tlc ∧
    (∀ t' c0 τ0 e0, MRes DD Θ M lc c0 → TyAt DD Θ (loc_pos lc) τ0 → Valid DD St t' →
       vconcl t' = VJ (loc_pos lc) c0 τ0 e0 → t' = tlc) ∧
    MemberReads DD Θ St M lc (reads tlc) ∧ (∀ X, MemberReads DD Θ St M lc X → a ∈ X) ∧
    addr_idx a ∈ written_at St (addr_pos a).
  Proof.
    intros Hx Hcl HTl Hvl Hkl Ha. destruct car_static as (HCU & HCU' & _).
    assert (HX : MemberReads DD Θ St M lc (reads tlc)) by (by exists clc, τlc, elc, tlc).
    split_and!; [exact Hx|by apply HCU|by apply HCU'|exact Hcl|exact HTl|exact Hvl|exact Hkl|exact Ha| |exact HX| |].
    - intros t' c0 τ0 e0 Hc0 HT0 Hv0 Hk0.
      exact (MemberReads_tree_unique _ _ _ _ _ _ _ _ _ _ _ Hwf (proj2 HM) Hc0 HT0 Hv0 Hk0 Hcl HTl Hvl Hkl).
    - intros X HX'. by rewrite (MemberReads_functional _ _ _ _ _ Hwf (proj2 HM) HX' HX).
    - destruct a as [ap ai]. cbn [addr_idx addr_pos]. apply written_at_spec. by eapply reads_in_addrs.
  Qed.

  (** Both projections of a traversal from [⟨i⟩ CF] are defined at every
      path of its type, in order (lem:deep-extent). *)
  Lemma car_defined τ' f πx :
    VWF DD Sp ρ (CMk i CF) τ' f → PathOf DD τ' πx →
    ∃ k1 k2, root_at (CMk i CF) πx = Some k1 ∧ root_at f πx = Some k2 ∧ k1 ≤ k2.
  Proof.
    intros (tv & Hv & Hk)%VWF_iff_tree Hπ.
    destruct (deep_core Sp tv Hv πx ltac:(by rewrite Hk)) as (k1 & k2 & H1 & H2 & H12 & _).
    rewrite Hk in H1, H2. cbn [vj_in vj_out] in H1, H2. exists k1, k2. split_and!; assumption.
  Qed.

  (** lem:ctor-advance-read. For every traversal over [S⁺] from [⟨i⟩ CF]
      at the type of [ρ], every [π_x] of that type and every [n] with
      [c(π_x) ≤ n < f(π_x)], [n ≠ i] where [π_x = ε]: a member [lc] of
      [C_J] (in [J]'s input [U], not in its output) has a traversal over
      [S] reading [ρ.π_x[n]], so the cell is in [lc]'s read set, and [n]
      is written at [ρ.π_x] in [S]. The route is the source's: the
      traversal is the chain-walk tree (lem:vwf-fun (1)); lem:deep-extent
      (items 3 and 4) makes the cell a read at [π_x]; it is not the root's
      tag read, so it lies in a child, which is the member's own tree over
      [S]. *)
  Theorem lem_ctor_advance_read τ' f πx n k1 k2 :
    VWF DD Sp ρ (CMk i CF) τ' f → TyAt DD Θ ρ τ' → PathOf DD τ' πx →
    root_at (CMk i CF) πx = Some k1 → root_at f πx = Some k2 → k1 ≤ n → n < k2 → (πx = [] → n ≠ i) →
    ∃ lc clc τlc elc tlc,
      CJ lc ∧ lc ∈ ac_U Ω ∧ lc ∉ ac_U ΩJ' ∧
      MRes DD Θ M lc clc ∧ TyAt DD Θ (loc_pos lc) τlc ∧ Valid DD St tlc ∧
      vconcl tlc = VJ (loc_pos lc) clc τlc elc ∧ MkAddr (pos_extend ρ πx) n ∈ reads tlc ∧
      (∀ t' c0 τ0 e0, MRes DD Θ M lc c0 → TyAt DD Θ (loc_pos lc) τ0 → Valid DD St t' →
         vconcl t' = VJ (loc_pos lc) c0 τ0 e0 → t' = tlc) ∧
      MemberReads DD Θ St M lc (reads tlc) ∧
      (∀ X, MemberReads DD Θ St M lc X → MkAddr (pos_extend ρ πx) n ∈ X) ∧
      n ∈ written_at St (pos_extend ρ πx).
  Proof.
    intros Hv HT' Hπ Hk1 Hk2 Hn1 Hn2 Hne.
    destruct car_cw as (HT & _ & _ & Hwl'' & _ & _ & c & tr & _ & Htr & Hk & _ & Hct).
    assert (τ' = τ) as -> by exact (TyAt_functional _ _ _ HT' HT).
    assert (Hwo : WriteOnce Sp) by apply Hwl''.
    (* the given traversal is the chain-walk tree *)
    apply VWF_iff_tree in Hv as (tv & Hvv & Hkv).
    destruct (lem_vwf_fun_functional _ _ _ _ _ _ _ _ Hwf Hwo Hvv Hkv Htr Hk) as [-> ->].
    (* lem:deep-extent at [π_x]: the cell is read at [π_x] *)
    destruct (lem_deep_extent Sp tr ρ (CMk i CF) τ c πx Hwo Htr Hk Hπ) as (i0 & e0 & Hi0 & He0 & _ & _ & H3 & H4).
    rewrite Hk1 in Hi0. injection Hi0 as <-. rewrite Hk2 in He0. injection He0 as <-.
    assert (Hread : ReadAt tr (MkAddr (pos_extend ρ πx) n) πx).
    { destruct (H3 n Hn1 Hn2) as [->|Hr]; [|exact Hr].
      destruct πx as [|κ π']; [|apply H4; [intros Hx; discriminate Hx|lia]].
      exfalso. apply (Hne eq_refl). rewrite root_at_nil in Hk1. injection Hk1 as Hk1. simpl in Hk1. lia. }
    (* not the root's tag read, so a child's *)
    destruct tr as [r kids].
    destruct (car_children (VNode r kids) Htr Hct) as (Hpos & Hi & Hcon & Hm & Hlen & Hfac & Hself).
    cbn [vt_inst vt_kids] in *.
    apply ReadAt_node_inv in Hread as [(-> & Hroot)|[(j & k & π' & Hj & Hk' & -> & Hr)|(j & k & Hj & Hk' & Hr)]].
    - (* the root read is [ρ[i]], excluded at [ε] *)
      exfalso. unfold root_cell in Hroot. cbn [vt_inst] in Hroot. injection Hroot as _ Hn.
      apply (Hne eq_refl). by rewrite Hn, Hi.
    - (* the [S j]-th factored child: [L^{ρ.(K, S j)}]'s tree *)
      rewrite Hm in Hj.
      destruct (Hfac (S j) ltac:(lia) ltac:(lia)) as (kj & cj & τj & gj & Hkj & Hkjv & Hkjc & Hres & HTj).
      replace (S j - 1) with j in Hkj by lia. rewrite Hk' in Hkj. injection Hkj as <-.
      exists (xf (S j)), cj, τj, gj, k.
      apply (car_witness (xf (S j)) cj τj gj k (MkAddr (pos_extend ρ (MkKey (vi_con r) (S j) :: π')) n));
        [left; exists (S j); split_and!; [lia|lia|done]|exact Hres|exact HTj|exact Hkjv|exact Hkjc|].
      exact (ReadAt_reads _ _ _ Hr).
    - (* a self-recursive child: [L'^ρ_{j-m}]'s tree *)
      rewrite Hm in Hj. assert (Hjl : j < m + p) by (rewrite <-Hlen; by eapply lookup_lt_Some).
      destruct car_counts as (_ & _ & HLs').
      destruct (lookup_lt_is_Some_2 Ls' (j - m)) as [a Ha]; [lia|].
      destruct (Hself (j - m) a Ha) as (sk & ck & ck' & Hsk & Hskv & Hskc & Hres).
      replace (m + (j - m)) with j in Hsk by lia. rewrite Hk' in Hsk. injection Hsk as <-.
      exists (MkLoc a ρ), ck, τ, ck', k.
      apply (car_witness (MkLoc a ρ) ck τ ck' k (MkAddr (pos_extend ρ πx) n));
        [right; exists a; split; [by eapply elem_of_list_lookup_2|done]|exact Hres|exact HT|exact Hskv|exact Hskc|].
      exact (ReadAt_reads _ _ _ Hr).
  Qed.

  (** The empty path: the excluded index is the new root cell [ρ[i]], the
      first index of the interval at [ε], read by the constructor's own
      tag premise over [S⁺]; it is unwritten in [S], so no read set over
      [S], in particular no [C_J] member's, contains it. *)
  Lemma car_empty_path τ' f :
    VWF DD Sp ρ (CMk i CF) τ' f →
    root_at (CMk i CF) [] = Some i ∧ i ∈ written_at Sp ρ ∧ i ∉ written_at St ρ ∧ MkAddr ρ i ∉ addrs St ∧
    (∃ tv, Valid DD Sp tv ∧ vconcl tv = VJ ρ (CMk i CF) τ' f ∧ root_cell tv = MkAddr ρ i ∧
       MkAddr ρ i ∈ reads tv) ∧
    ∀ lc X, CJ lc → MemberReads DD Θ St M lc X → MkAddr ρ i ∉ X.
  Proof.
    intros Hv. destruct car_cw as (_ & Hun & _).
    assert (Hfr : MkAddr ρ i ∉ addrs St) by (by rewrite <-written_at_spec).
    split_and!; [apply root_at_nil|apply dc_append_written; right; split; reflexivity|exact Hun|exact Hfr| |].
    - apply VWF_iff_tree in Hv as (tv & Hvv & Hk). exists tv.
      assert (Hpos : vi_pos (vt_inst tv) = ρ) by exact (f_equal vj_pos Hk).
      assert (Hi : vi_i (vt_inst tv) = i) by exact (f_equal (λ J, cur_idx (vj_in J)) Hk).
      assert (Hroot : root_cell tv = MkAddr ρ i) by (unfold root_cell; by rewrite Hpos, Hi).
      split_and!; [exact Hvv|exact Hk|exact Hroot|]. rewrite <-Hroot. exact (ReadAt_reads _ _ _ (root_read tv)).
    - intros lc X _ (c & τl & c' & tl & _ & _ & Hvl & _ & ->) Hin. apply Hfr. by eapply reads_in_addrs.
  Qed.

  (** ** Degenerate shapes *)

  (** [n = 0], a nullary constructor: [C_J] is empty, so no index is
      eligible; the interval at [ε] is [[i, i+1)] and empty elsewhere. *)
  Lemma car_nullary τ' f πx n k1 k2 :
    length τs = 0 → VWF DD Sp ρ (CMk i CF) τ' f → TyAt DD Θ ρ τ' → PathOf DD τ' πx →
    root_at (CMk i CF) πx = Some k1 → root_at f πx = Some k2 → k1 ≤ n → n < k2 → πx = [] ∧ n = i.
  Proof.
    intros Hn0 Hv HT Hπ H1 H2 Hn1 Hn2.
    assert (Hm0 : m = 0) by (pose proof (length_filter (λ σ, σ ≠ τ) τs); unfold num_factored; lia).
    destruct car_counts as (_ & _ & HLs').
    assert (HLs0 : Ls' = []) by (apply nil_length_inv; lia).
    enough (Hc0 : ¬ (πx = [] → n ≠ i)).
    { destruct πx as [|κ π]; [|exfalso; apply Hc0; intros Hx; discriminate Hx].
      split; [done|]. destruct (decide (n = i)) as [?|Hni]; [done|]. exfalso. apply Hc0. intros _. exact Hni. }
    intros Hne.
    destruct (lem_ctor_advance_read τ' f πx n k1 k2 Hv HT Hπ H1 H2 Hn1 Hn2 Hne)
      as (lc & _ & _ & _ & _ & [(jj & Hj1 & Hj2 & _)|(a & Ha & _)] & _); [lia|].
    rewrite HLs0 in Ha. by apply not_elem_of_nil in Ha.
  Qed.

  (** [m = 0]: the reading member is a self-recursive one. *)
  Corollary lem_ctor_advance_read_m0 τ' f πx n k1 k2 :
    m = 0 → VWF DD Sp ρ (CMk i CF) τ' f → TyAt DD Θ ρ τ' → PathOf DD τ' πx →
    root_at (CMk i CF) πx = Some k1 → root_at f πx = Some k2 → k1 ≤ n → n < k2 → (πx = [] → n ≠ i) →
    ∃ a X, a ∈ Ls' ∧ MemberReads DD Θ St M (MkLoc a ρ) X ∧ MkAddr (pos_extend ρ πx) n ∈ X.
  Proof.
    intros Hm0 Hv HT Hπ H1 H2 Hn1 Hn2 Hne.
    destruct (lem_ctor_advance_read τ' f πx n k1 k2 Hv HT Hπ H1 H2 Hn1 Hn2 Hne)
      as (lc & _ & _ & _ & tlc & [(jj & Hj1 & Hj2 & _)|(a & Ha & ->)] & _ & _ & _ & _ & _ & _ & _ & _ & HX & Hin & _);
      [lia|].
    exists a, (reads tlc). split_and!; [exact Ha|exact HX|exact (Hin _ HX)].
  Qed.

  (** [p = 0]: the reading member is a factored one. *)
  Corollary lem_ctor_advance_read_p0 τ' f πx n k1 k2 :
    p = 0 → VWF DD Sp ρ (CMk i CF) τ' f → TyAt DD Θ ρ τ' → PathOf DD τ' πx →
    root_at (CMk i CF) πx = Some k1 → root_at f πx = Some k2 → k1 ≤ n → n < k2 → (πx = [] → n ≠ i) →
    ∃ jj X, 1 ≤ jj ∧ jj ≤ m ∧ MemberReads DD Θ St M (xf jj) X ∧ MkAddr (pos_extend ρ πx) n ∈ X.
  Proof.
    intros Hp0 Hv HT Hπ H1 H2 Hn1 Hn2 Hne.
    destruct car_counts as (_ & _ & HLs'). rewrite Hp0 in HLs'. apply nil_length_inv in HLs'.
    destruct (lem_ctor_advance_read τ' f πx n k1 k2 Hv HT Hπ H1 H2 Hn1 Hn2 Hne)
      as (lc & _ & _ & _ & tlc & [(jj & Hj1 & Hj2 & ->)|(a & Ha & _)] & _ & _ & _ & _ & _ & _ & _ & _ & HX & Hin & _).
    - exists jj, (reads tlc). split_and!; [exact Hj1|exact Hj2|exact HX|exact (Hin _ HX)].
    - rewrite HLs' in Ha. by apply not_elem_of_nil in Ha.
  Qed.
End car.

(** ** [D = J]: Lean's form *)

(** [J] the root of a valid derivation at [Θ]; [⊢data], [M] of its sort,
    [S] a write log at [AllocPos M], swf:constraints, swf:nursery and
    swf:claims-walk at [J]'s input components, [M(l) = ⟨i⟩ CF]. The rule
    data [τs] and [Ls'] are [J]'s label's. *)
Theorem lem_ctor_advance_read_root {DD : Decls} {FD : list FunDecl} (tr : rtree TLabel) Θ G Ω K l vs τ̂ Ω' St M i CF :
  TValid DD FD tr → tconcl tr = JExp (MkEJ Θ G Ω (EData K l vs) τ̂ Ω') →
  WfDecl DD → MWF DD Θ M → WLog (AllocPos DD Θ M) St →
  CReal DD Θ St (tc_C G) M → Nursery DD Θ St M (ac_N Ω) → ClaimsWalk DD Θ St M (ac_U Ω) →
  MRes DD Θ M l (CMk i CF) →
  ∃ (τs : list Ty) (Ls' : list Atom),
    let CJ := dc_consumed K l (num_factored τs (lty_ty τ̂)) Ls' in
    (∀ x, x ∈ ac_U Ω' ↔ (x ∈ ac_U Ω ∧ ¬ CJ x) ∨ x = l) ∧ (∀ x, CJ x → x ∈ ac_U Ω) ∧ (∀ x, CJ x → x ∉ ac_U Ω') ∧
    ∀ τ' f πx n k1 k2, VWF DD (snoc St (MkAddr (loc_pos l) i) K) (loc_pos l) (CMk i CF) τ' f →
      TyAt DD Θ (loc_pos l) τ' → PathOf DD τ' πx →
      root_at (CMk i CF) πx = Some k1 → root_at f πx = Some k2 → k1 ≤ n → n < k2 → (πx = [] → n ≠ i) →
      ∃ lc X, CJ lc ∧ MemberReads DD Θ St M lc X ∧ MkAddr (pos_extend (loc_pos l) πx) n ∈ X ∧
        n ∈ written_at St (pos_extend (loc_pos l) πx).
Proof.
  intros Hv Hct Hwf HM Hwl Hcr Hnur Hwalk Hc.
  destruct (tinv_data tr Θ G Ω K l vs τ̂ Ω' Hv Hct) as (τs & Ls & Ls' & ks & -> & _).
  exists τs, Ls'. cbv zeta.
  destruct (car_static _ Θ Ω Hv St M HM Hnur Hwalk [] τs Ls Ls' Θ G Ω K l vs τ̂ Ω' eq_refl eq_refl eq_refl)
    as (HU & HU' & HUeq & _).
  split_and!; [exact HUeq|exact HU|exact HU'|].
  intros τ' f πx n k1 k2 Hvf HT Hπ H1 H2 Hn1 Hn2 Hne.
  destruct (lem_ctor_advance_read _ Θ G Ω (EData K l vs) τ̂ Ω' Hv Hct St M HM Hcr Hnur Hwalk [] τs Ls Ls' Θ G Ω
    K l vs τ̂ Ω' eq_refl eq_refl (AEnvEq_of_eq _ _ eq_refl) eq_refl eq_refl Hwf Hwl i CF Hc τ' f πx n k1 k2
    Hvf HT Hπ H1 H2 Hn1 Hn2 Hne) as (lc & _ & _ & _ & tlc & Hx & _ & _ & _ & _ & _ & _ & _ & _ & HX & Hin & Hw).
  exists lc, (reads tlc). split_and!; [exact Hx|exact HX|exact (Hin _ HX)|exact Hw].
Qed.
