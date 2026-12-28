(** * Atoms of a derivation's input are bound by no [letloc]
    (lem:root-atom-unbound)

    The Rocq counterpart of Lean's [lem_root_atom_unbound], [rootN_free],
    [rootU_free], [freeAtom_of_rootC], [free_pending_root] and
    [free_not_reenter] ([Results/RootAtomUnbound.lean],
    [Results/LivePrefix.lean]), at a valid, clause-complete derivation of an
    expression judgment whose subject satisfies scope discipline.

    [FreeAtom t L]: no [letloc] node of [t] binds [L] (an address-based
    statement: [LetlocAt] at every address).

    Item 1 ([rootN_free], [rootU_free], [rootC_free]): an atom with a
    location in the root input [N] or [U], or occurring in the root [C], is
    free. Suppose a [letloc] [B] at [a_B] binds it. [B]'s own freshness
    premise (lem:pinned) puts the atom nowhere in [B]'s input, while every
    boundary of the derivation follows the root input ([sandwich]); along
    the generating relation from the root input to [In(B)] the location
    leaves the set at a first edge, at some node [q] whose input precedes
    [In(B)]:
    - [N] ([Gen_N_loss], lem:nursery-exit's forms, rule by rule): the atom
      is among [q]'s own names (a constructor's destination and its other
      constructors' positions, a call's output family, an Advance-Tags
      whose chain root is its own argument); or [q]'s [C] is keyed by the
      location (a constructor's field link); or an entry of [q]'s [C] names
      the atom as its argument (an Advance-Tags whose chain root an
      [advanceField] entry names);
    - [U] ([Gen_U_step], [lem_claim_site]): a constructor consumes it, at a
      factored field (the destination's atom, own) or a chain location (a
      keyed entry); or a [letregion] masks it, and then its body introduced
      the location ([Gen_U_gain]: a constructor's destination or a call's
      output, own), the body's input holding nothing at the fresh region.
    An own name puts [q] inside [B]'s continuation ([scope_own]); a keyed
    entry is the root [C]'s (then the atom occurs at [In(B)]) or one a
    [letloc] records, which binds the atom and so is [B] ([letloc_unique]);
    a naming entry is the root [C]'s or one a [letloc] records, naming the
    atom in its own location expression, hence inside [B]'s continuation,
    and [q] inside it. Inside [B]'s continuation [In(q)] follows [In(B)],
    against its preceding it ([inside_absurd], [Flow_antisym]).

    Item 2 ([free_pending_root], [free_not_reenter]): for a free atom, a
    pending location at any boundary is pending at the root input, and an
    absent one stays absent: only a [letloc] adds to [N] ([pending_back],
    lem:nursery). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Names Results.Names
  Rename Envs Results.Envs Traversal Deriv Results.Deriv Chains Results.Chains Typing Results.Typing Coherent
  Results.Coherent Prepare Admission Results.Admission Results.AllocDomain Results.OutputAtoms Flow Results.Flow
  Results.Weaken Results.CEnv Results.Nursery Results.ClaimFlow Results.CallDisjoint Results.BinderScope.

(** A [letloc]'s argument location is among its location expression's names. *)
Lemma le_source_loc_names e r : le_source e = Some r → ∀ n, n ∈ loc_names r → n ∈ locexpr_names e.
Proof.
  destruct e as [R τ|l K|[τ l]|l K j t]; simpl; try discriminate; intros [= <-] n Hn; try done.
  unfold loc_names in *. set_solver.
Qed.

(** A chain root is the location itself or the argument of an entry. *)
Lemma ChainRoot_source C l r : ChainRoot C l r → r = l ∨ ∃ k e, C !! k = Some e ∧ le_source e = Some r.
Proof.
  induction 1 as [l Hl|l l' K k t r HC Hp Hr IH]; [by left|right].
  destruct IH as [->|(k' & e & Hk & He)]; [by exists l, (LAdvField l' K k t)|by exists k', e].
Qed.

Lemma letloc_bind_entry lab l le : letloc_entry lab = Some (l, le) → letloc_bind lab = Some (loc_atom l, loc_pos l).
Proof.
  unfold letloc_entry, letloc_bind. destruct (is_letloc_rule (lrule lab)); [|done].
  destruct (lconcl lab) as [[Θ G Ω e τ Ω']| | |]; try done. destruct e; try done. by intros [= -> ->].
Qed.

Lemma cenv_names_mono (C0 C : CEnv) n : (∀ k e, C0 !! k = Some e → C !! k = Some e) → n ∈ cenv_names C0 → n ∈ cenv_names C.
Proof.
  intros Hm (l & le & Hl & Hn)%elem_of_cenv_names. apply elem_of_cenv_names. exists l, le. split; [by apply Hm|done].
Qed.

Section root_atom.
  Context {DD : Decls} {FD : list FunDecl}.

  Local Tactic Notation "body_child" hyp(Hvs) uconstr(adeq) :=
    apply adeq in Hvs as (Hrule & k & -> & _ & Hp);
    first [apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & HNk & HUk & HOk)
          |apply PatPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & HNk & HUk & HOk)].

  (** ** Where a location leaves [N] *)

  Definition NLossAt (t : rtree TLabel) (q : NodeAddr) (lab : TLabel) (x : Loc) : Prop :=
    own_names lab (NAtom (loc_atom x)) ∨
    (∃ C, nodeC t q = Some C ∧ is_Some (C !! x)) ∨
    (∃ C k e r, nodeC t q = Some C ∧ C !! k = Some e ∧ le_source e = Some r ∧ loc_atom r = loc_atom x).

  Lemma nodeC_label t q lab : label_at t q = Some lab → nodeC t q = JC (lconcl lab).
  Proof. intros Hl. unfold nodeC. by rewrite Hl. Qed.

  Theorem Gen_N_loss t b1 b2 x :
    TValid DD FD t → Gen t b1 b2 → x ∈ BN t b1 → x ∉ BN t b2 →
    ∃ q lab, label_at t q = Some lab ∧ b1 = MkBnd q SIn ∧ NLossAt t q lab x.
  Proof.
    intros Hv Hg Hx Hx'.
    destruct Hg as [p r Hr Hos Hb|p r Hr Hbr Hb Hb0|p r Hr Hbr Hb Hb0|p Hr Hb Hb0|p Hr Hb0 Hb1|p Hr Hb Hb1
      |p i Hr Hi Hb Hbi|p i Hr Hi Hb Hbi];
      destruct (rname_at_Some _ _ _ Hr) as (s & Hs & Hrn); pose proof (TValid_subtree _ _ _ Hv Hs) as Hvs;
      assert (Hls : label_at t p = Some (rlabel s)) by (unfold label_at; by rewrite Hs);
      destruct s as [lab ks].
    - (* a one-step node: T-DataConstructor or T-App *)
      shapes Hvs; simpl in Hrn; subst r; try (kill_rule Hos).
      + exfalso. destruct j as [Θ [Γ Σ C] [A N U] e τ [A' N' U']]. apply adequacy_Var in Hvs as [Hr' _].
        destruct e as [[z|l]| | | | | |]; try done. destruct Hr' as (_ & _ & _ & (_ & HN & _)).
        rewrite (BN_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx. rewrite (BN_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'.
        simpl in *. by subst.
      + exfalso. destruct j as [Θ [Γ Σ C] [A N U] e τ [A' N' U']]. apply adequacy_ConcLoc in Hvs as [Hr' _].
        destruct e as [[z|l]| | | | | |]; try done. destruct Hr' as (_ & _ & _ & (_ & HN & _)).
        rewrite (BN_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx. rewrite (BN_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'.
        simpl in *. by subst.
      + (* T-App: the output family, on the output's atom *)
        destruct G0 as [Γ Σ C], Ω0 as [A N U], Ω1 as [A' N' U'].
        apply adequacy_App in Hvs as (Hr' & _). simpl in Hr'.
        destruct Hr' as (_ & _ & _ & _ & _ & _ & Hloc & _ & _ & _ & _ & _ & _ & HN & _).
        rewrite (BN_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx. rewrite (BN_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'.
        simpl in Hx, Hx'. exists p; eexists; split_and!; [exact Hls|done|]. left.
        exists (SExp (EApp fn locs args)). split; [done|]. simpl. right. apply elem_of_list_join.
        exists (loc_names (lty_loc t0)). split; [|apply elem_of_list_fmap_1; by eapply elem_of_list_lookup_2].
        destruct (decide (loc_atom x = loc_atom (lty_loc t0))) as [Heq|Hne]; [rewrite Heq; by left|].
        exfalso. apply Hx'. apply HN. split; [done|]. intros (π'' & _ & ->). simpl in Hne. done.
      + (* T-DataConstructor: its destination's atom, or a field link *)
        destruct G0 as [Γ Σ C], Ω0 as [A N U], Ω1 as [A' N' U'].
        apply adequacy_Data in Hvs as (Hr' & _). simpl in Hr'.
        destruct Hr' as (_ & _ & _ & _ & HLs & _ & Hfc & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HN & _).
        rewrite (BN_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx. rewrite (BN_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'.
        simpl in Hx, Hx'. exists p; eexists; split_and!; [exact Hls|done|].
        destruct (decide (loc_atom x = loc_atom l)) as [Ha|Ha].
        * left. exists (SExp (EData K l args)). split; [done|]. simpl. rewrite Ha. by left.
        * destruct (decide (loc_pos x = loc_pos l ∧ loc_atom x ∈ Ls)) as [[Hpx Ha']|Hno].
          -- right. left. exists C. split; [by rewrite (nodeC_label _ _ _ Hls)|].
             assert (x = MkLoc (loc_atom x) (loc_pos l)) as -> by (destruct x; simpl in *; by subst).
             apply elem_of_list_lookup in Ha' as (k & Hk).
             destruct (Hfc (S k) ltac:(lia) ltac:(apply lookup_lt_Some in Hk; lia)) as (aj & aj1 & τj & Haj & _ & _ & HC).
             simpl in Haj. rewrite Hk in Haj. injection Haj as <-. by eexists.
          -- exfalso. apply Hx'. apply HN. split_and!; [done| | |].
             ++ intros ->. by apply Ha.
             ++ intros a Ha' ->. apply Hno. by split.
             ++ intros (K' & j' & π' & _ & _ & ->). by apply Ha.
    - (* into a body: T-LetLoc-Advance-Tags subtracts; the others keep or add *)
      shapes Hvs; simpl in Hrn; subst r; try (kill_rule Hbr).
      1: exfalso; body_child Hvs adequacy_Pattern.
      6: exfalso; body_child Hvs adequacy_LetRegion.
      1, 6: rewrite (BN_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx;
        rewrite (BN_child t p _ 0 k SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx'; simpl in *; by subst.
      + exfalso. body_child Hvs adequacy_Start.
        rewrite (BN_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx.
        rewrite (BN_child t p _ 0 k SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx'. simpl in Hx, Hx'.
        apply Hx', HNk. by left.
      + (* T-LetLoc-Advance-Tags: the chain root's other-constructor positions *)
        body_child Hvs adequacy_Tags. simpl in Hrule. destruct Hrule as (_ & _ & _ & _ & HCR & _).
        rewrite (BN_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx.
        rewrite (BN_child t p _ 0 k SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx'. simpl in Hx, Hx'.
        assert (Hat : loc_atom x = L0).
        { destruct (decide (loc_atom x = L0)) as [Ha|Ha]; [done|]. exfalso. apply Hx', HNk. split; [by left|].
          intros (κ & π' & _ & _ & ->). by apply Ha. }
        exists p; eexists; split_and!; [exact Hls|done|].
        destruct (ChainRoot_source _ _ _ HCR) as [Heq|(k' & e' & Hk' & He')].
        * left. exists (SExp (ELetLoc l (LAdvTags l' K) e)). split; [done|]. simpl. apply elem_of_cons. right.
          rewrite <-Heq, <-Hat. by left.
        * right. right. exists C, k', e', (MkLoc L0 (loc_pos l)). split_and!; [by rewrite (nodeC_label _ _ _ Hls)|done|done|].
          by rewrite Hat.
      + exfalso. body_child Hvs adequacy_Field.
        rewrite (BN_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx.
        rewrite (BN_child t p _ 0 k SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx'. simpl in Hx, Hx'.
        apply Hx'. rewrite <-HNk. by apply elem_of_union_l.
      + exfalso. body_child Hvs adequacy_After.
        rewrite (BN_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx.
        rewrite (BN_child t p _ 0 k SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx'. simpl in Hx, Hx'.
        apply Hx', HNk. by left.
    - (* out of a body: the output is the body's *)
      exfalso. shapes Hvs; simpl in Hrn; subst r; try (kill_rule Hbr).
      6: { destruct Ω1 as [A' N' U']. body_child Hvs adequacy_LetRegion. destruct HOk as (_ & HN' & _).
           rewrite (BN_child t p _ 0 k SOut _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx.
           rewrite (BN_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'. simpl in *. by rewrite HN' in Hx. }
      1: body_child Hvs adequacy_Pattern. 2: body_child Hvs adequacy_Start. 3: body_child Hvs adequacy_Tags.
      4: body_child Hvs adequacy_Field. 5: body_child Hvs adequacy_After.
      all: rewrite (BN_child t p _ 0 k SOut _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx;
        rewrite (BN_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'; simpl in *;
        apply Hx'; by rewrite (AlCtxEq_N _ _ HOk).
    - exfalso. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Let in Hvs as (k0 & k1 & -> & _ & _ & H0 & _).
      apply ExpPrem_inv in H0 as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & HNk & _ & _).
      rewrite (BN_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx.
      rewrite (BN_child t p _ 0 k0 SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx'. simpl in *. by subst.
    - exfalso. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Let in Hvs as (k0 & k1 & -> & _ & _ & H0 & H1).
      apply ExpPrem_inv in H0 as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & _ & _ & HO0).
      apply ExpPrem_inv in H1 as (Gk1 & Ak1 & Nk1 & Uk1 & Ok1 & Hc1 & _ & _ & HN1 & _ & _).
      rewrite (BN_child t p _ 0 k0 SOut _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx.
      rewrite (BN_child t p _ 1 k1 SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc1)) in Hx'. simpl in *.
      apply Hx'. subst. by rewrite (AlCtxEq_N _ _ HO0).
    - exfalso. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Let in Hvs as (k0 & k1 & -> & _ & _ & _ & H1).
      apply ExpPrem_inv in H1 as (Gk1 & Ak1 & Nk1 & Uk1 & Ok1 & Hc1 & _ & _ & _ & _ & HO1).
      rewrite (BN_child t p _ 1 k1 SOut _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc1)) in Hx.
      rewrite (BN_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'. simpl in *. apply Hx'. by rewrite (AlCtxEq_N _ _ HO1).
    - exfalso. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Case in Hvs as (_ & Hlen & _ & Hks).
      destruct (child_of_HasBnd t p i Hbi) as (s' & k & Hs' & Hk). rewrite Hs in Hs'. injection Hs' as <-. simpl in Hk.
      destruct i as [|i]; [lia|].
      destruct (lookup_lt_is_Some_2 pats i) as [pt Hpt]; [apply lookup_lt_Some in Hk; lia|].
      destruct (Hks i pt k Hpt Hk) as (_ & Hp).
      apply PatPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & HNk & _ & _).
      rewrite (BN_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx.
      rewrite (BN_child t p _ (S i) k SIn _ _ _ _ _ Hs Hk ltac:(by rewrite Hc)) in Hx'. simpl in *. by subst.
    - exfalso. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Case in Hvs as (_ & Hlen & _ & Hks).
      destruct (child_of_HasBnd t p i Hbi) as (s' & k & Hs' & Hk). rewrite Hs in Hs'. injection Hs' as <-. simpl in Hk.
      destruct i as [|i]; [lia|].
      destruct (lookup_lt_is_Some_2 pats i) as [pt Hpt]; [apply lookup_lt_Some in Hk; lia|].
      destruct (Hks i pt k Hpt Hk) as (_ & Hp).
      apply PatPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & _ & _ & HOk).
      rewrite (BN_child t p _ (S i) k SOut _ _ _ _ _ Hs Hk ltac:(by rewrite Hc)) in Hx.
      rewrite (BN_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'. simpl in *. apply Hx'. by rewrite (AlCtxEq_N _ _ HOk).
  Qed.

  (** ** Where a location enters [U]: a constructor's destination or a call's output *)

  Theorem Gen_U_gain t b1 b2 x :
    TValid DD FD t → Gen t b1 b2 → x ∉ BU t b1 → x ∈ BU t b2 →
    ∃ q lab, label_at t q = Some lab ∧ b1 = MkBnd q SIn ∧ own_names lab (NAtom (loc_atom x)).
  Proof.
    intros Hv Hg Hx Hx'.
    destruct Hg as [p r Hr Hos Hb|p r Hr Hbr Hb Hb0|p r Hr Hbr Hb Hb0|p Hr Hb Hb0|p Hr Hb0 Hb1|p Hr Hb Hb1
      |p i Hr Hi Hb Hbi|p i Hr Hi Hb Hbi];
      destruct (rname_at_Some _ _ _ Hr) as (s & Hs & Hrn); pose proof (TValid_subtree _ _ _ Hv Hs) as Hvs;
      assert (Hls : label_at t p = Some (rlabel s)) by (unfold label_at; by rewrite Hs);
      destruct s as [lab ks].
    - shapes Hvs; simpl in Hrn; subst r; try (kill_rule Hos).
      + exfalso. destruct j as [Θ [Γ Σ C] [A N U] e τ [A' N' U']]. apply adequacy_Var in Hvs as [Hr' _].
        destruct e as [[z|l]| | | | | |]; try done. destruct Hr' as (_ & _ & _ & (_ & _ & HU)).
        rewrite (BU_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx. rewrite (BU_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'.
        simpl in *. by subst.
      + exfalso. destruct j as [Θ [Γ Σ C] [A N U] e τ [A' N' U']]. apply adequacy_ConcLoc in Hvs as [Hr' _].
        destruct e as [[z|l]| | | | | |]; try done. destruct Hr' as (_ & _ & _ & (_ & _ & HU)).
        rewrite (BU_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx. rewrite (BU_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'.
        simpl in *. by subst.
      + destruct G0 as [Γ Σ C], Ω0 as [A N U], Ω1 as [A' N' U'].
        apply adequacy_App in Hvs as (Hr' & _). simpl in Hr'.
        destruct Hr' as (_ & _ & _ & _ & _ & _ & Hloc & _ & _ & _ & _ & _ & _ & _ & HU).
        rewrite (BU_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx. rewrite (BU_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'.
        simpl in Hx, Hx'. subst U'. apply elem_of_union in Hx' as [Hx'|Hx'%elem_of_singleton]; [done|subst x].
        exists p; eexists; split_and!; [exact Hls|done|]. exists (SExp (EApp fn locs args)). split; [done|]. simpl. right.
        apply elem_of_list_join. exists (loc_names (lty_loc t0)).
        split; [by left|apply elem_of_list_fmap_1; by eapply elem_of_list_lookup_2].
      + destruct G0 as [Γ Σ C], Ω0 as [A N U], Ω1 as [A' N' U'].
        apply adequacy_Data in Hvs as (Hr' & _). simpl in Hr'.
        destruct Hr' as (Hl & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HU).
        rewrite (BU_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx. rewrite (BU_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'.
        simpl in Hx, Hx'. apply HU in Hx' as [(Hx' & _)|Hx']; [done|subst x].
        exists p; eexists; split_and!; [exact Hls|done|]. exists (SExp (EData K l args)). split; [done|]. simpl. by left.
    - exfalso. shapes Hvs; simpl in Hrn; subst r; try (kill_rule Hbr).
      1: body_child Hvs adequacy_Pattern. 2: body_child Hvs adequacy_Start. 3: body_child Hvs adequacy_Tags.
      4: body_child Hvs adequacy_Field. 5: body_child Hvs adequacy_After. 6: body_child Hvs adequacy_LetRegion.
      all: rewrite (BU_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx;
        rewrite (BU_child t p _ 0 k SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx'; simpl in *; by subst.
    - exfalso. shapes Hvs; simpl in Hrn; subst r; try (kill_rule Hbr).
      6: { destruct Ω1 as [A' N' U']. body_child Hvs adequacy_LetRegion. destruct HOk as (_ & _ & HU').
           simpl in Hrule. destruct Hrule as (_ & _ & _ & _ & _ & _ & HUf).
           rewrite (BU_child t p _ 0 k SOut _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx.
           rewrite (BU_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'. simpl in *. subst U'.
           apply Hx. rewrite HU'. by apply elem_of_filter in Hx' as [_ ?]. }
      1: body_child Hvs adequacy_Pattern. 2: body_child Hvs adequacy_Start. 3: body_child Hvs adequacy_Tags.
      4: body_child Hvs adequacy_Field. 5: body_child Hvs adequacy_After.
      all: rewrite (BU_child t p _ 0 k SOut _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx;
        rewrite (BU_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'; simpl in *;
        apply Hx; by rewrite <-(AlCtxEq_U _ _ HOk).
    - exfalso. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Let in Hvs as (k0 & k1 & -> & _ & _ & H0 & _).
      apply ExpPrem_inv in H0 as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & _ & HUk & _).
      rewrite (BU_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx.
      rewrite (BU_child t p _ 0 k0 SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx'. simpl in *. by subst.
    - exfalso. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Let in Hvs as (k0 & k1 & -> & _ & _ & H0 & H1).
      apply ExpPrem_inv in H0 as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & _ & _ & HO0).
      apply ExpPrem_inv in H1 as (Gk1 & Ak1 & Nk1 & Uk1 & Ok1 & Hc1 & _ & _ & _ & HU1 & _).
      rewrite (BU_child t p _ 0 k0 SOut _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx.
      rewrite (BU_child t p _ 1 k1 SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc1)) in Hx'. simpl in *.
      apply Hx. subst. by rewrite <-(AlCtxEq_U _ _ HO0).
    - exfalso. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Let in Hvs as (k0 & k1 & -> & _ & _ & _ & H1).
      apply ExpPrem_inv in H1 as (Gk1 & Ak1 & Nk1 & Uk1 & Ok1 & Hc1 & _ & _ & _ & _ & HO1).
      rewrite (BU_child t p _ 1 k1 SOut _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc1)) in Hx.
      rewrite (BU_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'. simpl in *. apply Hx. by rewrite <-(AlCtxEq_U _ _ HO1).
    - exfalso. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Case in Hvs as (_ & Hlen & _ & Hks).
      destruct (child_of_HasBnd t p i Hbi) as (s' & k & Hs' & Hk). rewrite Hs in Hs'. injection Hs' as <-. simpl in Hk.
      destruct i as [|i]; [lia|].
      destruct (lookup_lt_is_Some_2 pats i) as [pt Hpt]; [apply lookup_lt_Some in Hk; lia|].
      destruct (Hks i pt k Hpt Hk) as (_ & Hp).
      apply PatPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & _ & HUk & _).
      rewrite (BU_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx.
      rewrite (BU_child t p _ (S i) k SIn _ _ _ _ _ Hs Hk ltac:(by rewrite Hc)) in Hx'. simpl in *. by subst.
    - exfalso. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Case in Hvs as (_ & Hlen & _ & Hks).
      destruct (child_of_HasBnd t p i Hbi) as (s' & k & Hs' & Hk). rewrite Hs in Hs'. injection Hs' as <-. simpl in Hk.
      destruct i as [|i]; [lia|].
      destruct (lookup_lt_is_Some_2 pats i) as [pt Hpt]; [apply lookup_lt_Some in Hk; lia|].
      destruct (Hks i pt k Hpt Hk) as (_ & Hp).
      apply PatPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & _ & _ & HOk).
      rewrite (BU_child t p _ (S i) k SOut _ _ _ _ _ Hs Hk ltac:(by rewrite Hc)) in Hx.
      rewrite (BU_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'. simpl in *. apply Hx. by rewrite <-(AlCtxEq_U _ _ HOk).
  Qed.

  (** ** Binders, freedom *)

  Definition Binds (t : rtree TLabel) (a : NodeAddr) (L : Atom) : Prop :=
    ∃ lab l le, label_at t a = Some lab ∧ letloc_entry lab = Some (l, le) ∧ loc_atom l = L.

  (** No [letloc] of [t] binds [L]. *)
  Definition FreeAtom (t : rtree TLabel) (L : Atom) : Prop := ∀ p l le, LetlocAt t p l le → loc_atom l ≠ L.

  Lemma FreeAtom_intro t L : (∀ a, Binds t a L → False) → FreeAtom t L.
  Proof.
    intros H p l le Hl <-. destruct (LetlocAt_entry _ _ _ _ Hl) as (lab & Hlab & He). apply (H p). by exists lab, l, le.
  Qed.

  (** A binder's input: a boundary, its atom occurring nowhere there (lem:pinned). *)
  Lemma binder_input t a L :
    TValid DD FD t → Binds t a L →
    HasBnd t a ∧ ∃ Θ G Ω τ Ω', nodeJ t a = Some (Θ, G, Ω, τ, Ω') ∧ nodeC t a = Some (tc_C G) ∧
      ¬ StaticOcc G Ω (NAtom L).
  Proof.
    intros Hv (lab & l & le & Hl & He & <-). split.
    - destruct (letloc_entry_subj _ _ _ He) as [e0 Hs]. unfold jsubj in Hs.
      destruct (lconcl lab) as [j| | |] eqn:Hc; try done. injection Hs as Hj.
      apply (HasBnd_nonval t a lab j Hv Hl Hc). by rewrite Hj.
    - destruct (lem_pinned t a lab (loc_atom l) (loc_pos l) Hv Hl (letloc_bind_entry _ _ _ He))
        as (Θ & G & Ω & τ & Ω' & Hj & Hno).
      exists Θ, G, Ω, τ, Ω'. split_and!; [unfold nodeJ; by rewrite Hl|by rewrite (nodeC_label _ _ _ Hl), (JC_JStat _ _ _ _ _ _ Hj)|done].
  Qed.

  (** Inside a [letloc]'s continuation, a node's input follows the binder's. *)
  Lemma inside_absurd t aB q r :
    TValid DD FD t → ClauseComplete t → HasBnd t aB → HasBnd t q → q = aB ++ 0 :: r →
    Flow t (MkBnd q SIn) (MkBnd aB SIn) → False.
  Proof.
    intros Hv Hcc HB Hq -> Hf.
    destruct (sandwich_at t aB (MkBnd (aB ++ 0 :: r) SIn) Hv Hcc HB Hq ltac:(by eexists)) as [Hf' _].
    pose proof (Flow_antisym _ _ _ Hf Hf') as Heq. injection Heq as Heq.
    apply (f_equal length) in Heq. rewrite length_app in Heq. simpl in Heq. lia.
  Qed.

  (** ** The three readings at a node before the binder *)

  Context (t : rtree TLabel) (Θ : Theta) (G : TyCtx) (Ω : AlCtx) (e : Expr) (τ : LTy) (Ω' : AlCtx).
  Context (Hv : TValid DD FD t) (Hcc : ClauseComplete t) (Hc : tconcl t = JExp (MkEJ Θ G Ω e τ Ω'))
    (Hsc : ScopeDisc e).

  Lemma root_expclause : ExpClause (tconcl t).
  Proof. by rewrite Hc. Qed.

  Lemma root_subj : jsubj (tconcl t) = Some (SExp e).
  Proof. by rewrite Hc. Qed.

  Lemma root_C : JC (tconcl t) = Some (tc_C G).
  Proof. by rewrite Hc. Qed.

  (** An own name at a node before the binder. *)
  Lemma own_absurd aB L q lab :
    Binds t aB L → HasBnd t q → label_at t q = Some lab → own_names lab (NAtom L) →
    Flow t (MkBnd q SIn) (MkBnd aB SIn) → False.
  Proof.
    intros HB Hq Hl Hown Hf. pose proof HB as (labB & l & le & HlB & He & <-).
    destruct (scope_own aB t (SExp e) labB l le q lab Hv root_expclause root_subj Hsc HlB He Hl Hown) as [r ->].
    exact (inside_absurd t aB _ r Hv Hcc (proj1 (binder_input t aB _ Hv HB)) Hq eq_refl Hf).
  Qed.

  (** An entry of the root [C] naming the atom: it occurs at the binder's input. *)
  Lemma rootC_absurd aB L : Binds t aB L → NAtom L ∈ cenv_names (tc_C G) → False.
  Proof.
    intros HB Hn. destruct (binder_input t aB L Hv HB) as (_ & Θb & Gb & Ωb & τb & Ωb' & _ & HC & Hno).
    apply Hno. right. right. left. apply (cenv_names_mono (tc_C G)); [|done].
    intros k e' Hk. exact (cenv_mono aB t (tc_C G) (tc_C Gb) Hv root_C HC k e' Hk).
  Qed.

  (** A node before the binder whose [C] is keyed by a location on its atom. *)
  Lemma keyed_absurd aB L q x C :
    Binds t aB L → HasBnd t q → nodeC t q = Some C → is_Some (C !! x) → loc_atom x = L →
    Flow t (MkBnd q SIn) (MkBnd aB SIn) → False.
  Proof.
    intros HB Hq HC [ex Hx] Ha Hf.
    destruct (proj1 (lem_cenv t q (tc_C G) C Hv root_C HC x ex) Hx) as [Hr|(a0 & r & lab2 & -> & Hl2 & He2)].
    - apply (rootC_absurd aB L HB). rewrite <-Ha. by apply (cenv_key_atom _ _ ex).
    - pose proof HB as (labB & l & le & HlB & He & HaL).
      assert (a0 = aB) as ->.
      { exact (letloc_unique a0 t (SExp e) aB lab2 labB x ex l le Hv root_expclause root_subj Hsc Hl2 He2 HlB He
          ltac:(by rewrite Ha, HaL)). }
      exact (inside_absurd t aB _ r Hv Hcc (proj1 (binder_input t aB _ Hv HB)) Hq eq_refl Hf).
  Qed.

  (** A node before the binder whose [C] has an entry naming the atom as its argument. *)
  Lemma named_absurd aB L q C k ek r' :
    Binds t aB L → HasBnd t q → nodeC t q = Some C → C !! k = Some ek → le_source ek = Some r' →
    loc_atom r' = L → Flow t (MkBnd q SIn) (MkBnd aB SIn) → False.
  Proof.
    intros HB Hq HC Hk Hs Ha Hf.
    destruct (proj1 (lem_cenv t q (tc_C G) C Hv root_C HC k ek) Hk) as [Hr|(a0 & r & lab2 & -> & Hl2 & He2)].
    - apply (rootC_absurd aB L HB). apply elem_of_cenv_names. exists k, ek. split; [done|]. right.
      apply (le_source_loc_names ek r' Hs). rewrite <-Ha. by left.
    - pose proof HB as (labB & l & le & HlB & He & HaL).
      assert (Hown : own_names lab2 (NAtom (loc_atom l))).
      { destruct (letloc_entry_subj _ _ _ He2) as [e2 Hs2]. exists (SExp (ELetLoc k ek e2)). split; [done|]. simpl.
        apply elem_of_cons. right. apply (le_source_loc_names ek r' Hs). rewrite HaL, <-Ha. by left. }
      destruct (scope_own aB t (SExp e) labB l le a0 lab2 Hv root_expclause root_subj Hsc HlB He Hl2 Hown) as [r'' ->].
      apply (inside_absurd t aB _ (r'' ++ 0 :: r) Hv Hcc (proj1 (binder_input t aB _ Hv HB)) Hq); [by rewrite <-app_assoc|done].
  Qed.

  (** The path from the root input to a binder's input. *)
  Lemma to_binder aB L : Binds t aB L → rtc (Gen t) (MkBnd [] SIn) (MkBnd aB SIn).
  Proof.
    intros HB. destruct (sandwich t Hv Hcc root_expclause (MkBnd aB SIn) (proj1 (binder_input t aB L Hv HB))) as [[_ [_ H]] _].
    exact H.
  Qed.

  Lemma flow_of_path b1 b2 b3 : Gen t b1 b2 → rtc (Gen t) b2 b3 → BndIn t b3 → Flow t b1 b3.
  Proof.
    intros Hg Hr Hb. split; [exact (proj1 (Gen_BndIn _ _ _ Hg))|split; [done|]]. by eapply rtc_l.
  Qed.

  (** ** Item 1 *)

  Theorem rootN_free x : x ∈ ac_N Ω → FreeAtom t (loc_atom x).
  Proof.
    intros Hx. apply FreeAtom_intro. intros aB HB.
    destruct (binder_input t aB _ Hv HB) as (HBb & Θb & Gb & Ωb & τb & Ωb' & HJ & _ & Hno).
    assert (Hx0 : x ∈ BN t (MkBnd [] SIn)) by (by rewrite (BN_at t [] t SIn Θ G Ω τ Ω' (subtree_at_root t) ltac:(by rewrite Hc))).
    assert (HxB : x ∉ BN t (MkBnd aB SIn)).
    { unfold BN. simpl. rewrite HJ. simpl. intros HxN. apply Hno. right. right. right. right. left.
      apply atom_locset. by exists x. }
    destruct (rtc_first_entry (Gen t) (λ b, x ∉ BN t b) _ _ (to_binder aB _ HB) ltac:(by intros []) HxB)
      as (b1 & b2 & _ & Hg & Hb1 & Hb2 & Hr).
    assert (Hb1' : x ∈ BN t b1) by (destruct (decide (x ∈ BN t b1)); tauto).
    destruct (Gen_N_loss t b1 b2 x Hv Hg Hb1' Hb2) as (q & lab & Hl & -> & Hloss).
    pose proof (proj1 (Gen_BndIn _ _ _ Hg)) as Hq.
    pose proof (flow_of_path _ _ _ Hg Hr HBb) as Hf.
    destruct Hloss as [Hown|[(C & HC & Hk)|(C & k & ek & r' & HC & Hk & Hs & Ha)]].
    - exact (own_absurd aB _ q lab HB Hq Hl Hown Hf).
    - exact (keyed_absurd aB _ q x C HB Hq HC Hk eq_refl Hf).
    - exact (named_absurd aB _ q C k ek r' HB Hq HC Hk Hs Ha Hf).
  Qed.

  Theorem rootU_free x : x ∈ ac_U Ω → FreeAtom t (loc_atom x).
  Proof.
    intros Hx. apply FreeAtom_intro. intros aB HB.
    destruct (binder_input t aB _ Hv HB) as (HBb & Θb & Gb & Ωb & τb & Ωb' & HJ & _ & Hno).
    assert (Hx0 : x ∈ BU t (MkBnd [] SIn)) by (by rewrite (BU_at t [] t SIn Θ G Ω τ Ω' (subtree_at_root t) ltac:(by rewrite Hc))).
    assert (HxB : x ∉ BU t (MkBnd aB SIn)).
    { unfold BU. simpl. rewrite HJ. simpl. intros HxU. apply Hno. right. right. right. right. right.
      apply atom_locset. by exists x. }
    destruct (rtc_first_entry (Gen t) (λ b, x ∉ BU t b) _ _ (to_binder aB _ HB) ltac:(by intros []) HxB)
      as (b1 & b2 & _ & Hg & Hb1 & Hb2 & Hr).
    assert (Hb1' : x ∈ BU t b1) by (destruct (decide (x ∈ BU t b1)); tauto).
    pose proof (flow_of_path _ _ _ Hg Hr HBb) as Hf.
    destruct (Gen_U_step t b1 b2 x Hv Hg Hb1' Hb2) as [(q & -> & -> & Hcons)|(q & -> & -> & Hmask)].
    - (* a constructor consumes it: a factored field (own) or a chain location (keyed) *)
      destruct Hcons as ((s & τs & Ls & Ls' & Hs & Hrl) & HxIn & HxOut).
      pose proof (TValid_subtree _ _ _ Hv Hs) as Hvs. destruct s as [lab ks]. simpl in Hrl.
      destruct (data_label lab ks τs Ls Ls' Hvs Hrl) as (Θq & Gq & Ωq & K & l & args & tq & Ωq' & ->).
      assert (Hl : label_at t q = Some (MkTLabel (RData τs Ls Ls') (JExp (MkEJ Θq Gq Ωq (EData K l args) tq Ωq'))))
        by (unfold label_at; by rewrite Hs).
      rewrite (BU_at t q _ SIn _ _ _ _ _ Hs eq_refl) in HxIn. rewrite (BU_at t q _ SOut _ _ _ _ _ Hs eq_refl) in HxOut.
      simpl in HxIn, HxOut. destruct Gq as [Γq Σq Cq], Ωq as [Aq Nq Uq], Ωq' as [Aq' Nq' Uq'].
      apply adequacy_Data in Hvs as (Hrule & _).
      destruct (lem_claim_site DD τs Ls Ls' Θq Γq Σq Cq Aq Nq Uq K l args tq Aq' Nq' Uq' x Hrule HxIn HxOut)
        as ([((jj & _ & _ & ->) & _)|((tt & a & _ & -> & Hk) & _)] & _); cbv zeta in *.
      + apply (own_absurd aB _ q _ HB (proj1 (Gen_BndIn _ _ _ Hg)) Hl); [|done].
        exists (SExp (EData K l args)). split; [done|]. simpl. by left.
      + apply (keyed_absurd aB _ q (MkLoc a (loc_pos l)) Cq HB (proj1 (Gen_BndIn _ _ _ Hg)) ltac:(by rewrite (nodeC_label _ _ _ Hl))
          Hk eq_refl Hf).
    - (* a [letregion] masks it: the body introduced it *)
      destruct Hmask as (Hrn & HxIn & HxOut & labq & Θq & Gq & Ωq & e0 & τa & tq & Ωq' & R & Hlq & Hcq & HR & Hpos).
      assert (Hb0 : HasBnd t (q ++ [0])) by exact (proj1 (Gen_BndIn _ _ _ Hg)).
      destruct (subtree_at t q) as [sq|] eqn:Hsq; [|unfold label_at in Hlq; by rewrite Hsq in Hlq].
      unfold label_at in Hlq. rewrite Hsq in Hlq. injection Hlq as Hlq. destruct sq as [labs ks]. simpl in Hlq. subst labs.
      pose proof (TValid_subtree _ _ _ Hv Hsq) as Hvs. destruct labq as [rq Jq]. simpl in Hcq. subst Jq.
      destruct (rname_at_Some _ _ _ Hrn) as (s' & Hs' & Hrn'). rewrite Hsq in Hs'. injection Hs' as <-. simpl in Hrn'.
      destruct rq; simpl in Hrn'; try discriminate.
      destruct Ωq as [Aq Nq Uq], Ωq' as [Aq' Nq' Uq']. apply adequacy_LetRegion in Hvs as (Hrule & k & -> & _ & Hp).
      apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hck & <- & _ & _ & <- & _).
      simpl in Hrule. destruct Hrule as (_ & (_ & _ & _ & _ & _ & HfU) & _).
      (* nothing at the fresh region in the body's input *)
      assert (HxB0 : x ∉ BU t (MkBnd (q ++ [0]) SIn)).
      { rewrite (BU_child t q _ 0 k SIn _ _ _ _ _ Hsq eq_refl ltac:(by rewrite Hck)). simpl. intros HxU.
        apply HfU. apply elem_of_locset_names. exists x. split; [done|]. right. rewrite Hpos. by left. }
      destruct (sandwich_at t (q ++ [0]) (MkBnd (q ++ [0]) SOut) Hv Hcc Hb0 Hb0 ltac:(done)) as [[_ [_ Hr0]] _].
      destruct (rtc_first_entry (Gen t) (λ b, x ∈ BU t b) _ _ Hr0 HxB0 HxIn) as (c1 & c2 & _ & Hg' & Hc1 & Hc2 & Hr').
      destruct (Gen_U_gain t c1 c2 x Hv Hg' Hc1 Hc2) as (q' & lab' & Hl' & -> & Hown).
      apply (own_absurd aB _ q' lab' HB (proj1 (Gen_BndIn _ _ _ Hg')) Hl' Hown).
      apply (flow_of_path _ _ _ Hg'); [|exact HBb]. eapply rtc_transitive; [exact Hr'|]. eapply rtc_l; [exact Hg|exact Hr].
  Qed.

  Theorem rootC_free L : NAtom L ∈ cenv_names (tc_C G) → FreeAtom t L.
  Proof. intros Hn. apply FreeAtom_intro. intros aB HB. exact (rootC_absurd aB L HB Hn). Qed.

  (** ** Item 2 *)

  Theorem free_pending_root x b : FreeAtom t (loc_atom x) → BndIn t b → x ∈ BN t b → x ∈ ac_N Ω.
  Proof.
    intros Hf Hb Hx. destruct (sandwich t Hv Hcc root_expclause b Hb) as [Hfl _].
    pose proof (pending_back t _ _ x Hv Hfl Hx Hf) as H.
    by rewrite (BN_at t [] t SIn Θ G Ω τ Ω' (subtree_at_root t) ltac:(by rewrite Hc)) in H.
  Qed.

  Theorem free_not_reenter x b b' : FreeAtom t (loc_atom x) → Flow t b b' → x ∉ BN t b → x ∉ BN t b'.
  Proof. intros Hf Hfl Hx Hx'. by apply Hx, (pending_back t b b' x Hv Hfl Hx' Hf). Qed.
End root_atom.

(** lem:root-atom-unbound, as stated: a clause-complete derivation of an
    expression judgment whose term satisfies global binder uniqueness and
    scope discipline ([SinglyBoundAgainst]); only its scope discipline is
    read, through [SinglyBound_ScopeDisc_main], which also reads the
    uniqueness of region binders, but not of atom binders. *)
Theorem lem_root_atom_unbound DD FD t Θ G Ω e τ Ω' Lb Rb :
  TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') → SinglyBoundAgainst e FD Lb Rb →
  (∀ L, (∃ l, l ∈ ac_N Ω ∧ loc_atom l = L) ∨ (∃ l, l ∈ ac_U Ω ∧ loc_atom l = L) ∨ NAtom L ∈ cenv_names (tc_C G) →
     FreeAtom t L) ∧
  (∀ x, FreeAtom t (loc_atom x) →
     (∀ b, BndIn t b → x ∈ BN t b → x ∈ ac_N Ω) ∧ (∀ b b', Flow t b b' → x ∉ BN t b → x ∉ BN t b')).
Proof.
  intros Hv Hcc Hc Hsb. pose proof (SinglyBound_ScopeDisc_main _ _ _ _ Hsb) as Hsc. split.
  - intros L [(l & Hl & <-)|[(l & Hl & <-)|Hn]].
    + eapply rootN_free; eassumption.
    + eapply rootU_free; eassumption.
    + eapply rootC_free; eassumption.
  - intros x Hf. split.
    + intros b Hb Hx. eapply free_pending_root; eassumption.
    + intros b b' Hfl Hx. eapply free_not_reenter; eassumption.
Qed.
