(** * lem:preservation-dc: swf:node-order at the constructor post-state

    The -dc proof's paragraph "Clause swf:node-order", the Rocq counterpart
    of Lean's [member_nodeOrder_extend] and [dc_nodeOrder]
    ([Results/DCNodeOrder.lean]). The clause is read at every node
    occurrence (every subtree, [subtrees]) of every valid traversal tree
    over [S⁺ = S · (ρ[i], K)] of every member of [U_o], at its resolution
    and its position's type.

    - [member_nodeorder_extend]: a member of [U] at its resolution and
      type has, over an extension [S'] of [S] (write-once), only one valid
      tree: the input claims-walk tree (lem:vwf-fun (1),
      [cov_member_extend]). That tree is valid over [S], reads only cells
      of [S], and at each of its node occurrences the input clause's
      stamps hold over [S'] ([Extends_Stamp]).
    - [dc_nodeorder_core]: at the constructor instance [J] (the root of its
      derivation, the [cov] context of [SoCal.Results.CoverDatacon]): a
      retained member ([lu ∈ U], not consumed) is
      [member_nodeorder_extend]'s case; the destination's tree is the
      actual chain-walk tree ([cov_facts], by uniqueness). At its root, the
      root cell is the appended [ρ[i]],
      stamped [|S|] ([Stamp_snoc_last]); every other cell it reads is read
      by a child, lies in [addrs S] ([reads_in_addrs]) and is stamped below
      [|S|] ([Stamp_lt]) — stamp order, not index order. Every node
      occurrence inside a child is a node of a consumed member's input
      tree: the [j]-th factored child is the tree of [L^{ρ.(K,j)}] at
      [M(L^{ρ.(K,j)})], the [k]-th self-recursive child that of [L'^ρ_k]
      at [M(L'^ρ_k)] ([cov_facts]), both members of [K_J ⊆ U]
      ([dc_consumed_U]), so [member_nodeorder_extend] applies at the
      child's actual subtree. No derivation is chosen: every tree read is
      the one given or the one the input supplies. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Store Results.Store Syntax Envs Results.Envs Resolve
  Results.Resolve Traversal Results.Traversal Results.VWFMeta Deriv Typing Alloc Results.Alloc StoreWF
  Results.StoreWF Results.ChainWalk Results.DCStep Results.CoverDatacon.

(** ** A consumable member's traversal over an extension *)

Section member.
  Context {DD : Decls} {Θ : Theta}.

  Lemma member_nodeorder_extend St St' M U x c τ c' t :
    WfDecl DD → MAtomsUnique M → Extends St St' → WriteOnce St' → ClaimsWalk DD Θ St M U →
    NodeOrder DD Θ St M U → x ∈ U → MRes DD Θ M x c → TyAt DD Θ (loc_pos x) τ → Valid DD St' t →
    vconcl t = VJ (loc_pos x) c τ c' →
    Valid DD St t ∧ (∀ a, a ∈ reads t → a ∈ addrs St) ∧
    ∀ t', t' ∈ subtrees t → ∀ a, a ∈ reads t' → a ≠ MkAddr (vi_pos (vt_inst t')) (vi_i (vt_inst t')) →
      ∃ n0 n, Stamp St' (MkAddr (vi_pos (vt_inst t')) (vi_i (vt_inst t'))) n0 ∧ Stamp St' a n ∧ n < n0.
  Proof.
    intros Hwf Hu Hext Hwo Hw Hno Hx Hc HT Hv Hk.
    destruct (cov_member_extend St St' M U x Hwf Hu Hext Hwo Hw Hx)
      as (c0 & τ0 & c0' & tr & Hc0 & HT0 & Hv0 & Hv0' & Hk0 & _).
    rewrite (MRes_functional _ _ _ _ Hu Hc Hc0), (TyAt_functional _ _ _ HT HT0) in Hk.
    destruct (lem_vwf_fun_functional St' _ _ _ _ _ _ _ Hwf Hwo Hv Hk Hv0' Hk0) as [_ ->].
    split_and!; [done|intros a; by apply (reads_in_addrs (DD := DD))|].
    intros t' Ht' a Ha Hne.
    destruct (Hno x c0 τ0 c0' tr t' Hx Hc0 HT0 Hv0 Hk0 Ht' a Ha Hne) as (n0 & n & H0 & H1 & Hlt).
    exists n0, n. split_and!; [by eapply Extends_Stamp|by eapply Extends_Stamp|done].
  Qed.
End member.

(** ** The clause at the constructor instance *)

Section dco.
  Context {DD : Decls} {FD : list FunDecl}.
  Context (τs : list Ty) (Ls Ls' : list Atom) (Θ : Theta) (Γ : TEnv) (Σ : LocSet) (C : CEnv) (A : AEnv)
    (N U : LocSet) (K : Con) (l : Loc) (vs : list Val) (t : LTy) (A' : AEnv) (N' U' : LocSet)
    (ks : list (rtree TLabel)).
  Context (HvD : TValid DD FD (RNode (MkTLabel (RData τs Ls Ls')
    (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K l vs) t (MkAlCtx A' N' U')))) ks)).
  Context (St : Store) (M : MEnv) (HM : MWF DD Θ M) (Hwf : WfDecl DD) (Hwl : WLog (AllocPos DD Θ M) St)
    (Hcr : CReal DD Θ St C M) (Hnur : Nursery DD Θ St M N) (Hwalk : ClaimsWalk DD Θ St M U).
  Context (i : nat) (CF : gmap Key cursor) (Hc : MRes DD Θ M l (CMk i CF)).

  Local Notation ρ := (loc_pos l).
  Local Notation τ := (lty_ty t).
  Local Notation Sp := (snoc St (MkAddr (loc_pos l) i) K).

  (** Every child of the destination's chain-walk tree is the input tree
      of a member of [U] (a consumed member, [K_J]), at its resolution and
      position type, valid over [S]. *)
  Lemma dco_kids tr f :
    vconcl tr = VJ ρ (CMk i CF) τ f → Valid DD Sp tr →
    ∀ k, k ∈ vt_kids tr → ∃ x c0 τ0 c0', x ∈ U ∧ MRes DD Θ M x c0 ∧ TyAt DD Θ (loc_pos x) τ0 ∧
      Valid DD St k ∧ vconcl k = VJ (loc_pos x) c0 τ0 c0'.
  Proof.
    intros Hk Hv.
    pose proof (cov_rule _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HvD) as Hr.
    pose proof (cov_wo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HvD St M HM Hwl Hcr Hnur Hwalk i CF Hc) as Hwo.
    destruct (cov_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HvD St M HM Hwf Hwl Hcr Hnur Hwalk i CF Hc)
      as (tr0 & f0 & Hv0 & Hk0 & _ & _ & _ & Hcls & Hfac & Hself & _).
    destruct (lem_vwf_fun_functional Sp _ _ _ _ _ _ _ Hwf Hwo Hv Hk Hv0 Hk0) as [_ ->].
    intros k Hk'. destruct (Hcls k Hk') as [(jj & H1 & H2 & Hj)|(kk & a' & Ha' & Hj)].
    - destruct (Hfac jj H1 H2) as (kj & cj & τj & gj & Hkj & Hkjv & Hkc & _ & Hxr & _ & _ & HTj & _).
      rewrite Hj in Hkj. injection Hkj as <-.
      exists (MkLoc (loc_atom l) (pos_extend ρ [MkKey K jj])), cj, τj, gj. split_and!; try done.
      apply (dc_consumed_U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr). left. by exists jj.
    - destruct (Hself kk a' Ha') as (sk & Hsk & Hskv & Hskc & Hres & _).
      rewrite Hj in Hsk. injection Hsk as <-.
      exists (MkLoc a' ρ), (f0 kk), τ, (f0 (S kk)).
      split_and!; [|done|exact (cov_TyAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HvD St M HM Hwl Hcr Hnur Hwalk i CF Hc)
        |done|done].
      apply (dc_consumed_U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr). right.
      exists a'. split; [by eapply elem_of_list_lookup_2|done].
  Qed.

  Theorem dc_nodeorder_core : NodeOrder DD Θ St M U → NodeOrder DD Θ Sp M U'.
  Proof.
    intros Hno lu c τ' c' tr t' Hlu Hc' HT Hv Hk Ht' a Ha Hne.
    pose proof (cov_rule _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HvD) as Hr.
    pose proof (cov_wo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HvD St M HM Hwl Hcr Hnur Hwalk i CF Hc) as Hwo.
    pose proof (cov_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HvD St M HM Hwl Hcr Hnur Hwalk i CF Hc) as Hext.
    pose proof (cov_TyAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HvD St M HM Hwl Hcr Hnur Hwalk i CF Hc) as HTd.
    apply (dc_U' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr lu) in Hlu as [[HluU _]| ->].
    - (* a retained member: its input tree, carried *)
      exact (proj2 (proj2 (member_nodeorder_extend St Sp M U lu c τ' c' tr Hwf (proj2 HM) Hext Hwo Hwalk Hno
        HluU Hc' HT Hv Hk)) t' Ht' a Ha Hne).
    - (* the destination: the actual chain-walk tree *)
      rewrite (MRes_functional _ _ _ _ (proj2 HM) Hc' Hc), (TyAt_functional _ _ _ HT HTd) in Hk.
      pose proof (dco_kids tr c' Hk Hv) as Hkids.
      destruct (cov_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HvD St M HM Hwf Hwl Hcr Hnur Hwalk i CF Hc)
        as (tr0 & f0 & Hv0 & Hk0 & _ & _ & Hreads & _).
      destruct (lem_vwf_fun_functional Sp _ _ _ _ _ _ _ Hwf Hwo Hv Hk Hv0 Hk0) as [_ <-].
      destruct tr as [r kids].
      assert (Hroot : MkAddr (vi_pos r) (vi_i r) = MkAddr ρ i).
      { pose proof (f_equal vj_pos Hk) as Hp. pose proof (f_equal (λ J, cur_idx (vj_in J)) Hk) as Hi.
        cbn in Hp, Hi. by rewrite Hp, Hi. }
      cbn [subtrees] in Ht'. apply elem_of_cons in Ht' as [->|Ht'].
      + (* the root node: the appended cell outstamps every other cell it reads *)
        cbn [vt_inst] in Hne |- *. rewrite Hroot in Hne |- *.
        apply Hreads in Ha as [Ha|(k & Hk' & Ha)]; [done|].
        destruct (Hkids k Hk') as (x & c0 & τ0 & c0' & _ & _ & _ & Hkv & _).
        pose proof (reads_in_addrs (DD := DD) St k a Hkv Ha) as Haddr. apply Stamp_iff_addrs in Haddr as [n Hn].
        exists (length St), n. split_and!; [apply Stamp_snoc_last|by eapply Extends_Stamp|by eapply Stamp_lt].
      + (* a node inside a child: a consumed member's input tree *)
        apply elem_of_list_join in Ht' as (sts & Ht' & Hsts). apply elem_of_list_fmap in Hsts as (k & -> & Hk').
        destruct (Hkids k Hk') as (x & c0 & τ0 & c0' & Hx & Hx0 & HTx & Hkv & Hkc).
        exact (proj2 (proj2 (member_nodeorder_extend St Sp M U x c0 τ0 c0' k Hwf (proj2 HM) Hext Hwo Hwalk Hno
          Hx Hx0 HTx (Valid_extend St Sp k Hext Hwo Hkv) Hkc)) t' Ht' a Ha Hne).
  Qed.
End dco.
