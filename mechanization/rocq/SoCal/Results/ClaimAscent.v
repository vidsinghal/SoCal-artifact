(** * Parent-field consumption (lem:claim-ascent)

    The Rocq counterpart of Lean's [lem_claim_ascent] and
    [DescendsWith.idx_le] ([Results/ClaimAscent.lean]). For a consumable
    location [L_u^{R.π.κ}] of the root input, [κ] one key, and a branch [S]
    containing the root input, the least consumer [C] of it on [S]
    (cor:claim-removal-reader-first) exists, and exactly one of:

    - (A) direct parent consumption: [C] consumes it at the factored-field
      site, as the field [κ] of its destination [L_u^{R.π}], which stands
      in the root input's [N];
    - (B) consumption through a self-recursive chain: [C] consumes it at
      the chain site, at a destination [L_a^{R.π.κ}] in the root input's
      [N]; lem:claim-descends from [L_a] and [C] on [S] gives the sequence
      ending at the factored consumer [K_z] with destination [L_z^{R.π}] in
      the root input's [N], the chain root of [A(R.π)], and
      [idx M(L_z^{R.π.κ}) < idx M(L_u^{R.π.κ})].

    The [K] of the source's statement is [C] in (A) and [K_z] in (B); both
    lie on [S], take a factored field at [R.π.κ] and have their destination
    in the root input's [N]. Exclusivity is lem:claim-site's: its two sites
    exclude each other at one instance ([A ∧ ¬B] or [B ∧ ¬A]).

    No lem:claim-below, preservation or all-path written bound is assumed. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Names Results.Names Rename Envs Results.Envs Resolve Results.Resolve Traversal Results.Traversal Results.VWFMeta
  Deriv Results.Deriv Chains Results.Chains Typing Results.Typing Coherent Results.Coherent Prepare Admission
  Results.Admission Alloc Results.Alloc StoreWF Results.AllocDomain Results.OutputAtoms Flow Results.Flow
  Results.Weaken Results.CEnv Results.Nursery Results.ClaimFlow Results.CallDisjoint Results.BinderScope
  Results.RootAtom Results.ChainDense Results.ClaimDescends.

Section ascent.
  Context {DD : Decls} {FD : list FunDecl}.
  Context (t : rtree TLabel) (Θ : Theta) (G : TyCtx) (Ω : AlCtx) (e : Expr) (τ : LTy) (Ω' : AlCtx).
  Context (Hv : TValid DD FD t) (Hcc : ClauseComplete t) (Hc : tconcl t = JExp (MkEJ Θ G Ω e τ Ω'))
    (Hsc : ScopeDisc e).
  Context (St : Store) (M : MEnv).
  Context (Hu : MAtomsUnique M) (Hcr : CReal DD Θ St (tc_C G) M) (Hnur : Nursery DD Θ St M (ac_N Ω))
    (Hstr : Straddler DD Θ (tc_C G) (ac_A Ω) (ac_N Ω)) (Hsort : AOfSort DD Θ (ac_A Ω))
    (Hout : ∀ y, y ∈ ac_U Ω' → pos_path (loc_pos y) = []).

  (** Along a descending sequence the root index never rises. *)
  Lemma DescendsWith_idx_le Sb ρ0 κ a p n ls ks cz :
    DescendsWith (DD := DD) t Θ G Ω M Sb ρ0 κ a p n ls ks cz →
    ∀ i, i ≤ n → ∀ c0 ci, MRes DD Θ M (MkLoc (ls 0) (pos_extend ρ0 [κ])) c0 →
      MRes DD Θ M (MkLoc (ls i) (pos_extend ρ0 [κ])) ci → cur_idx ci ≤ cur_idx c0.
  Proof.
    intros (_ & _ & _ & _ & Hpend & Hidx & _) i. induction i as [|i IH]; intros Hi c0 ci H0 Hi'.
    - by rewrite (MRes_functional _ _ _ _ Hu Hi' H0).
    - destruct (Hnur _ (Hpend i ltac:(lia))) as (cp & Hcp & _).
      pose proof (Hidx i ltac:(lia) cp ci Hcp Hi'). pose proof (IH ltac:(lia) c0 cp H0 Hcp). lia.
  Qed.

  (** The two sites at one constructor exclude each other. *)
  Lemma sites_exclusive c x d d' κ : FieldConsumes DD t c x d κ → ChainConsumes DD t c x d' → False.
  Proof.
    intros (τs & Ls & Ls' & Θc & Γc & Σc & Cc & Ac & Nc & Uc & K & args & tc & Ac' & Nc' & Uc' & jj & [Hl Hr] & -> & Hj1 & Hj2 & Hx)
      (τs2 & Ls2 & Ls2' & Θc2 & Γc2 & Σc2 & Cc2 & Ac2 & Nc2 & Uc2 & K2 & args2 & tc2 & Ac2' & Nc2' & Uc2' & tt & a &
       [Hl2 _] & Htt & Hx2).
    rewrite Hl in Hl2. injection Hl2 as <- <- <- <- <- <- <- <- <- <- <- <- <- <- <- <-.
    rewrite Hx in Hx2. destruct d as [Ld [Rd πd]]. unfold pos_extend in Hx2. simpl in Hx2. injection Hx2 as _ Hπ.
    apply (f_equal length) in Hπ. rewrite length_app in Hπ. simpl in Hπ. lia.
  Qed.

  Theorem ascent_core Sb ρ1 κ E0 Lu :
    Branch t Sb → MkBnd [] SIn ∈ Sb → Observe DD Θ (ac_A Ω) (pos_region ρ1) [] (OLoc E0) →
    MkLoc Lu (pos_extend ρ1 [κ]) ∈ ac_U Ω →
    ∃ c, FirstAfter t Sb (MkLoc Lu (pos_extend ρ1 [κ])) (MkBnd [] SIn) c ∧
      ((FieldConsumes DD t c (MkLoc Lu (pos_extend ρ1 [κ])) (MkLoc Lu ρ1) κ ∧ MkLoc Lu ρ1 ∈ ac_N Ω ∧
        ¬ ∃ d, ChainConsumes DD t c (MkLoc Lu (pos_extend ρ1 [κ])) d) ∨
       ((∃ La n ls ks cz,
          ChainConsumes DD t c (MkLoc Lu (pos_extend ρ1 [κ])) (MkLoc La (pos_extend ρ1 [κ])) ∧
          MkLoc La (pos_extend ρ1 [κ]) ∈ ac_N Ω ∧
          DescendsWith (DD := DD) t Θ G Ω M Sb ρ1 κ La c n ls ks cz ∧
          ∀ cu cz', MRes DD Θ M (MkLoc Lu (pos_extend ρ1 [κ])) cu → MRes DD Θ M (MkLoc (ls n) (pos_extend ρ1 [κ])) cz' →
            cur_idx cz' < cur_idx cu) ∧
        ¬ ∃ d, FieldConsumes DD t c (MkLoc Lu (pos_extend ρ1 [κ])) d κ)).
  Proof.
    intros HS Hin HA0 HxU. set (x := MkLoc Lu (pos_extend ρ1 [κ])) in *.
    assert (Hxp : pos_path (loc_pos x) ≠ []) by (unfold x, pos_extend; simpl; by destruct (pos_path ρ1)).
    assert (Hxo : x ∉ BU t (MkBnd [] SOut)).
    { rewrite (BU_root_out t Θ G Ω τ Ω' ltac:(by rewrite Hc)). intros Hx. by apply Hxp, Hout. }
    assert (Hx0 : x ∈ BU t (MkBnd [] SIn)) by (by rewrite (BU_at t [] t SIn Θ G Ω τ Ω' (subtree_at_root t) ltac:(by rewrite Hc))).
    destruct (cor_claim_removal_reader_first t Sb (MkBnd [] SIn) x Hv Hcc (root_expclause t Θ G Ω e τ Ω' Hc) HS Hin Hx0 Hxo
      (or_intror Hxp)) as (c & Hcon & Hfl & Hleast & _).
    assert (Hfirst : FirstAfter t Sb x (MkBnd [] SIn) c) by (split_and!; done).
    pose proof (rootU_free t Θ G Ω e τ Ω' Hv Hcc Hc Hsc x HxU) as Hfx.
    destruct (consumes_data t Hv c x (proj1 Hcon)) as (τs & Ls & Ls' & Θc & Γc & Σc & Cc & Ac & Nc & Uc & K & d &
      args & tc & Ac' & Nc' & Uc' & HD & HxIn & HxOut & HCc & HBN).
    pose proof HD as [Hld Hrd].
    pose proof (branch_BndIn t Sb _ HS (proj1 (proj2 Hcon))) as HcIn.
    destruct (lem_claim_site DD τs Ls Ls' Θc Γc Σc Cc Ac Nc Uc K d args tc Ac' Nc' Uc' x Hrd HxIn HxOut)
      as ([((jj & Hj1 & Hj2 & Hxf) & _)|((tt & a' & Htt & Hxc & _) & _)] & _ & HdN); cbv zeta in *.
    - (* (A) direct parent consumption *)
      unfold x, pos_extend in Hxf. destruct d as [Ld [Rd πd]]. destruct ρ1 as [R1 π1]. simpl in *.
      injection Hxf as Hat HRr Hπ. subst Ld Rd. apply app_inj_tail in Hπ as [<- ->].
      assert (HF : FieldConsumes DD t c x (MkLoc Lu (MkPos R1 π1)) (MkKey K jj)).
      { exists τs, Ls, Ls', Θc, Γc, Σc, Cc, Ac, Nc, Uc, K, args, tc, Ac', Nc', Uc', jj. split_and!; done. }
      exists c. split; [exact Hfirst|]. left. split_and!.
      + exact HF.
      + apply (free_pending_root t Θ G Ω e τ Ω' Hv Hcc Hc (MkLoc Lu (MkPos R1 π1)) (MkBnd c SIn) Hfx HcIn). by rewrite HBN.
      + intros (d' & Hd'). exact (sites_exclusive c x _ _ _ HF Hd').
    - (* (B) consumption through a self-recursive chain *)
      assert (HCh : ChainConsumes DD t c x d).
      { exists τs, Ls, Ls', Θc, Γc, Σc, Cc, Ac, Nc, Uc, K, args, tc, Ac', Nc', Uc', tt, a'. split_and!; done. }
      destruct (chain_step t Θ G Ω e τ Ω' Hv Hcc Hc St M c x d Hu Hcr HCh HcIn Hfx) as (Hfd & HdNr & Hlt).
      assert (Hdpos : loc_pos d = pos_extend ρ1 [κ]) by (rewrite Hxc in *; unfold x in *; simplify_eq; done).
      assert (Hdeq : d = MkLoc (loc_atom d) (pos_extend ρ1 [κ])) by (destruct d; simpl in *; by subst).
      assert (HdD : DestAt (DD := DD) t c (MkLoc (loc_atom d) (pos_extend ρ1 [κ]))) by (rewrite <-Hdeq; by do 16 eexists).
      destruct (Hnur d HdNr) as (cd & Hcd & _).
      destruct (descends_core t Θ G Ω e τ Ω' Hv Hcc Hc St M Hu Hcr Hnur Hstr Hsort Hout Sb ρ1 κ E0 HS HA0 (S (cur_idx cd))
        (loc_atom d) c HdD (proj1 (proj2 Hcon)) ltac:(by rewrite <-Hdeq) Hfd
        ltac:(intros c' Hc'; rewrite <-Hdeq in Hc'; rewrite (MRes_functional _ _ _ _ Hu Hc' Hcd); lia))
        as (n & ls & ks & cz & Hds).
      exists c. split; [exact Hfirst|]. right. split.
      + exists (loc_atom d), n, ls, ks, cz. split_and!; [by rewrite <-Hdeq|by rewrite <-Hdeq|exact Hds|].
        intros cu cz' Hcu Hcz. pose proof Hds as (H0 & _).
        assert (Hcd' : MRes DD Θ M (MkLoc (ls 0) (pos_extend ρ1 [κ])) cd) by (rewrite H0, <-Hdeq; exact Hcd).
        pose proof (DescendsWith_idx_le Sb ρ1 κ _ c n ls ks cz Hds n ltac:(lia) cd cz' Hcd' Hcz).
        pose proof (Hlt cu cd Hcu Hcd). lia.
      + intros (d' & Hd'). exact (sites_exclusive c x _ _ _ Hd' HCh).
  Qed.
End ascent.

(** lem:claim-ascent, as stated: lem:claim-descends's hypotheses on the
    derivation, [L_u^{R.π.κ}] in the root input's [U], [S] a branch
    containing the root input. *)
Theorem lem_claim_ascent DD FD t Θ G Ω e τ Ω' St M Lb Rb Sb ρ1 κ E0 Lu :
  WfDecl DD → WLog (AllocPos DD Θ M) St →
  TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') →
  AOfSort DD Θ (ac_A Ω) → MWF DD Θ M →
  StoreWF DD Θ (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) M St →
  SinglyBoundAgainst e FD Lb Rb →
  (∀ y, y ∈ ac_U Ω' → pos_path (loc_pos y) = []) →
  Observe DD Θ (ac_A Ω) (pos_region ρ1) [] (OLoc E0) →
  MkLoc Lu (pos_extend ρ1 [κ]) ∈ ac_U Ω →
  Branch t Sb → MkBnd [] SIn ∈ Sb →
  ∃ c, FirstAfter t Sb (MkLoc Lu (pos_extend ρ1 [κ])) (MkBnd [] SIn) c ∧
    ((FieldConsumes DD t c (MkLoc Lu (pos_extend ρ1 [κ])) (MkLoc Lu ρ1) κ ∧ MkLoc Lu ρ1 ∈ ac_N Ω ∧
      ¬ ∃ d, ChainConsumes DD t c (MkLoc Lu (pos_extend ρ1 [κ])) d) ∨
     ((∃ La n ls ks cz,
        ChainConsumes DD t c (MkLoc Lu (pos_extend ρ1 [κ])) (MkLoc La (pos_extend ρ1 [κ])) ∧
        MkLoc La (pos_extend ρ1 [κ]) ∈ ac_N Ω ∧
        DescendsWith (DD := DD) t Θ G Ω M Sb ρ1 κ La c n ls ks cz ∧
        ∀ cu cz', MRes DD Θ M (MkLoc Lu (pos_extend ρ1 [κ])) cu → MRes DD Θ M (MkLoc (ls n) (pos_extend ρ1 [κ])) cz' →
          cur_idx cz' < cur_idx cu) ∧
      ¬ ∃ d, FieldConsumes DD t c (MkLoc Lu (pos_extend ρ1 [κ])) d κ)).
Proof.
  intros _ _ Hv Hcc Hc Hsort [_ Hu] Hswf Hsb Hout HA0 HxU HS Hin.
  destruct Hswf as (_ & Hcr & _ & Hnur & _ & _ & _ & _ & _ & _ & _ & Hstr & _).
  exact (ascent_core t Θ G Ω e τ Ω' Hv Hcc Hc (SinglyBound_ScopeDisc_main _ _ _ _ Hsb) St M Hu Hcr Hnur Hstr Hsort Hout
    Sb ρ1 κ E0 Lu HS Hin HA0 HxU).
Qed.
