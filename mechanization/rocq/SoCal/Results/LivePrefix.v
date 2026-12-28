(** * lem:live-prefix: the pending field-link prefix

    The Rocq counterpart of Lean's [lem_live_prefix]
    ([Results/LivePrefix.lean]).

    Let [E = A(ρ₀)] at the root input, [L_x^{ρ₀} = root_C(E)], both
    [L_x^{ρ₀}] and [L_x^{ρ₀.(DC,j)}] pending at the root input, and [K] a
    T-DataConstructor of the derivation, at its actual address [c], with
    destination [L_x^{ρ₀}] consuming [L_x^{ρ₀.(DC,j)}] as its [j]-th
    factored field ([FieldConsumes]). For the chain root's witnessing
    sequence [L_0 = L_x, …, L_r = E]:
    1. every [L_ι^{ρ₀}] is pending at the root input;
    2. every link is an [advanceField] form at [DC];
    3. its field indices are exactly [1, …, r];
    4. [r < j].

    The induction runs to [min(r, j)]: at step [ι+1], [K]'s own field link
    [L'_{ι+1}] (a premise of [K], at [K]'s [C]) is either a root entry —
    then swf:chains' uniqueness of a pending location's use identifies it
    with [L_{ι+1}] — or recorded by a T-LetLoc-Advance-Field enclosing [K],
    whose [A] premise observes [L_ι] at [ρ₀]; lem:entry-follows from the
    root input to that rule then ends with a replacement installing [L_ι],
    which is no [letloc] (the atom occurs in the root [C], lem:pinned) and
    so a T-DataConstructor removing [L_ι^{ρ₀}] from its output [N], which
    no later rule restores (lem:nursery (1)), while [K] asks it pending.
    Step 4: at [ι = j], [K]'s [j]-th link's realization would need a
    traversal from [M(L_x^{ρ₀.(DC,j)})], whose cell is unwritten
    (swf:nursery).

    Store well-formedness is read at the root input only: constraint
    realization, swf:nursery and swf:chains' second conjunct. The
    derivation's interior judgments are read through their rules. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Names Results.Names Rename Envs Results.Envs Resolve Results.Resolve Traversal Results.Traversal Results.VWFMeta
  Deriv Results.Deriv Chains Results.Chains Typing Results.Typing Coherent Results.Coherent Prepare Admission
  Results.Admission Alloc Results.Alloc StoreWF Results.AllocDomain Results.OutputAtoms Flow Results.Flow
  Results.Weaken Results.CEnv Results.Nursery Results.ClaimFlow Results.CallDisjoint Results.BinderScope
  Results.RootAtom Results.ChainDense Results.ClaimDescends Results.NurseryClear Results.EntryFollows
  Results.ChainForward.

(** The chain root is outside the field links. *)
Lemma ChainRoot_not_field C l r : ChainRoot C l r → ¬ InFieldLinks C r.
Proof. induction 1; done. Qed.

Section helpers.
  Context {DD : Decls} {FD : list FunDecl}.

  (** A [letloc] entry of [advanceField] form is a T-LetLoc-Advance-Field
      node, observing the form's argument at its own position at its
      input. *)
  Lemma letloc_field_obs t a lab kk la Ka ia ta :
    TValid DD FD t → label_at t a = Some lab → letloc_entry lab = Some (kk, LAdvField la Ka ia ta) →
    lrule lab = RField ∧ ∃ Θa Ga Ωa τa Ωa', nodeJ t a = Some (Θa, Ga, Ωa, τa, Ωa') ∧
      ObsAt DD Θa (ac_A Ωa) (loc_pos kk) (OLoc la).
  Proof.
    intros Hv Hl He. unfold label_at in Hl. destruct (subtree_at t a) as [s|] eqn:Hs; [|done]. injection Hl as Hl.
    pose proof (TValid_subtree _ _ _ Hv Hs) as Hvs. destruct s as [lab0 ks]. simpl in Hl. subst lab0.
    unfold letloc_entry in He. shapes Hvs; simpl in He; try done.
    injection He as -> -> -> -> ->. apply adequacy_Field in Hvs as (Hr & _). simpl in Hr.
    split; [done|]. exists Θ0, (MkTyCtx Γ Σ C), (MkAlCtx A N U), t0, Ω1. split; [|apply Hr].
    by rewrite (nodeJ_at t a _ Hs).
  Qed.

  (** A [letloc] node from its label. *)
  Lemma LetlocAt_of_label t p lab j lb le e0 :
    label_at t p = Some lab → is_letloc_rule (lrule lab) = true → lconcl lab = JExp j → ej_e j = ELetLoc lb le e0 →
    LetlocAt t p lb le.
  Proof.
    intros Hl Hr Hj He. destruct j as [Θj Gj Ωj ej τj Ωj']. simpl in He. subst ej.
    exists lab, e0, Θj, Gj, Ωj, τj, Ωj'. done.
  Qed.

  Lemma nodeJ_label t p lab j : label_at t p = Some lab → lconcl lab = JExp j →
    nodeJ t p = Some (ej_theta j, ej_ty j, ej_in j, ej_t j, ej_out j).
  Proof. intros Hl Hj. unfold nodeJ. rewrite Hl. simpl. by rewrite Hj. Qed.
End helpers.

Section live.
  Context {DD : Decls} {FD : list FunDecl}.
  Context (t : rtree TLabel) (Θ : Theta) (G : TyCtx) (Ω : AlCtx) (e : Expr) (τ : LTy) (Ω' : AlCtx).
  Context (Hv : TValid DD FD t) (Hcc : ClauseComplete t) (Hc : tconcl t = JExp (MkEJ Θ G Ω e τ Ω')).
  Context (St : Store) (M : MEnv) (HM : MWF DD Θ M) (Hcr : CReal DD Θ St (tc_C G) M)
    (Hnur : Nursery DD Θ St M (ac_N Ω)) (Huse : ChainsUses (tc_C G) (ac_N Ω)).

  Lemma lp_ExpClause : ExpClause (tconcl t). Proof. by rewrite Hc. Qed.
  Lemma lp_IsExpOrPat : IsExpOrPat (tconcl t). Proof. by rewrite Hc. Qed.
  Lemma lp_theta : judg_theta (tconcl t) = Θ. Proof. by rewrite Hc. Qed.
  Lemma lp_JC : JC (tconcl t) = Some (tc_C G). Proof. by rewrite Hc. Qed.
  Lemma lp_BA : BA t (MkBnd [] SIn) = ac_A Ω.
  Proof. unfold BA. simpl. rewrite (nodeJ_at t [] t eq_refl), Hc. done. Qed.

  (** lem:live-prefix's core, at the root's store well-formedness clauses
      it reads. *)
  Theorem live_prefix_core ρ0 DC j E Lx c :
    ObsAt DD Θ (ac_A Ω) ρ0 (OLoc E) → ChainRoot (tc_C G) E (MkLoc Lx ρ0) →
    MkLoc Lx ρ0 ∈ ac_N Ω → MkLoc Lx (pos_extend ρ0 [MkKey DC j]) ∈ ac_N Ω →
    FieldConsumes DD t c (MkLoc Lx (pos_extend ρ0 [MkKey DC j])) (MkLoc Lx ρ0) (MkKey DC j) →
    ∀ r (ls : nat → Atom), ls 0 = Lx → ls r = loc_atom E →
      (∀ i, 1 ≤ i → i ≤ r → ∃ K' k tt,
         tc_C G !! MkLoc (ls i) ρ0 = Some (LAdvField (MkLoc (ls (i - 1)) ρ0) K' k tt)) →
      (∀ i, i ≤ r → MkLoc (ls i) ρ0 ∈ ac_N Ω) ∧
      (∀ i, 1 ≤ i → i ≤ r → ∃ tt, tc_C G !! MkLoc (ls i) ρ0 = Some (LAdvField (MkLoc (ls (i - 1)) ρ0) DC i tt)) ∧
      r < j.
  Proof.
    intros HE Hroot HN0 HN1 Hfc r ls H0 Hr Hlinks.
    assert (HEp : E = MkLoc (ls r) ρ0).
    { rewrite Hr. pose proof (Observe_loc_pos DD _ _ _ _ _ HE) as Hp. destruct E as [a q], ρ0; simpl in *. by subst. }
    pose proof (ChainRoot_not_field _ _ _ Hroot) as Hnf.
    (* the chain's links are distinct: its root is no field link *)
    assert (Hdist : ∀ i, i < r → ls i ≠ ls r).
    { intros i Hi Heq.
      assert (Hback : ∀ k, k ≤ i → ls (i - k) = ls (r - k)).
      { induction k as [|k IH]; intros Hk; [by rewrite !Nat.sub_0_r|].
        specialize (IH ltac:(lia)).
        destruct (Hlinks (i - k) ltac:(lia) ltac:(lia)) as (K1 & k1 & t1 & E1).
        destruct (Hlinks (r - k) ltac:(lia) ltac:(lia)) as (K2 & k2 & t2 & E2).
        rewrite IH, E2 in E1. injection E1 as Ea _ _ _.
        replace (i - S k) with (i - k - 1) by lia. replace (r - S k) with (r - k - 1) by lia. done. }
      pose proof (Hback i ltac:(lia)) as Hb. rewrite Nat.sub_diag, H0 in Hb.
      destruct (Hlinks (r - i) ltac:(lia) ltac:(lia)) as (K1 & k1 & t1 & E1).
      apply Hnf. rewrite Hb. by do 4 eexists. }
    (* the chain's atoms occur in the root [C]: bound by no [letloc] *)
    assert (Hfree : 1 ≤ r → ∀ i, i ≤ r → FreeAtom t (ls i)).
    { intros Hr1 i Hi. apply (rootC_free t Θ G Ω e τ Ω' Hv Hc). apply elem_of_cenv_names.
      destruct i as [|i].
      - destruct (Hlinks 1 ltac:(lia) Hr1) as (K1 & k1 & t1 & E1). simpl in E1.
        do 2 eexists. split; [exact E1|]. right. apply (le_source_loc_names (LAdvField (MkLoc (ls 0) ρ0) K1 k1 t1) (MkLoc (ls 0) ρ0) eq_refl). apply elem_of_loc_names. by left.
      - destruct (Hlinks (S i) ltac:(lia) Hi) as (K1 & k1 & t1 & E1).
        do 2 eexists. split; [exact E1|]. left. apply elem_of_loc_names. by left. }
    (* the constructor [K] at [c] *)
    destruct Hfc as (τs & Ls & Ls' & Θc & Γc & Σc & Cc & Ac & Nc & Uc & K & args & tc & Ac' & Nc' & Uc' & jj &
      [Hlab Hrule] & Hκ & Hj1 & Hjm & _).
    injection Hκ as <- <-.
    pose proof Hrule as Hr'. simpl in Hr'.
    destruct Hr' as (_ & _ & _ & _ & _ & _ & Hchain & _ & _ & HdN & _ & HLsN & _).
    assert (HBc : HasBnd t c) by (apply (HasBnd_nonval t c _ _ Hv Hlab eq_refl); by intros v ?).
    assert (HBNc : BN t (MkBnd c SIn) = Nc) by (unfold BN; simpl; by rewrite (nodeJ_label t c _ _ Hlab eq_refl)).
    assert (HnC : nodeC t c = Some Cc) by (unfold nodeC; by rewrite Hlab).
    assert (HKN : ∀ i a, i ≤ num_factored τs (lty_ty tc) → (Lx :: Ls) !! i = Some a → MkLoc a ρ0 ∈ Nc).
    { intros [|i] a Hi Ha; simpl in Ha; [injection Ha as <-; exact HdN|].
      apply (HLsN (S i) a); [lia|lia|]. simpl. by rewrite Nat.sub_0_r. }
    (* the invariant *)
    set (P := λ i, MkLoc (ls i) ρ0 ∈ ac_N Ω ∧ (Lx :: Ls) !! i = Some (ls i) ∧
      (1 ≤ i → ∃ tt, tc_C G !! MkLoc (ls i) ρ0 = Some (LAdvField (MkLoc (ls (i - 1)) ρ0) DC i tt))).
    assert (Hmain : ∀ n, n ≤ r → n ≤ j → ∀ i, i ≤ n → P i).
    { induction n as [|n IH]; intros Hnr Hnj i Hi.
      { assert (i = 0) as -> by lia. split_and!; [by rewrite H0|by rewrite H0|lia]. }
      destruct (decide (i ≤ n)) as [Hin|Hin]; [apply IH; lia|]. assert (i = S n) as -> by lia.
      destruct (IH ltac:(lia) ltac:(lia) n ltac:(lia)) as (HPN & HPL & _).
      destruct (Hchain (S n) ltac:(lia) ltac:(lia)) as (aj & aj1 & τj & Haj & Haj1 & _ & HCk).
      simpl in Haj1. rewrite Nat.sub_0_r in Haj1. rewrite HPL in Haj1. injection Haj1 as <-.
      destruct (Hlinks (S n) ltac:(lia) Hnr) as (K2 & k2 & t2 & HCl). simpl in HCl. rewrite Nat.sub_0_r in HCl.
      destruct (cenv_decomp (DD := DD) (FD := FD) c t (tc_C G) Cc Hv lp_JC HnC _ _ HCk)
        as [Hroot0|(a0 & rr & labL & Hca & HlL & HeL)].
      - (* (i) [K]'s link is a root entry: the one use of the pending [L_n] *)
        assert (Heq : MkLoc aj ρ0 = MkLoc (ls (S n)) ρ0)
          by (exact (Huse (MkLoc (ls n) ρ0) _ _ _ _ HPN Hroot0 HCl eq_refl eq_refl)).
        injection Heq as Heq'. split_and!.
        + apply (free_pending_root t Θ G Ω e τ Ω' Hv Hcc Hc _ (MkBnd c SIn)); [apply Hfree; lia|exact HBc|].
          rewrite HBNc, <-Heq'. apply (HKN (S n) aj); [lia|done].
        + by rewrite <-Heq'.
        + intros _. rewrite Heq' in Hroot0. exists (MkLTy τj (MkLoc Lx (pos_extend ρ0 [MkKey DC (S n)]))).
          simpl. rewrite Nat.sub_0_r. exact Hroot0.
      - (* (ii) a [letloc] enclosing [K] records it: impossible *)
        exfalso.
        destruct (letloc_field_obs t a0 labL _ _ _ _ _ Hv HlL HeL) as (_ & Θa & Ga & Ωa & τa & Ωa' & HJa & Hoa).
        simpl in Hoa.
        assert (HBa : HasBnd t a0).
        { unfold letloc_entry in HeL. destruct (is_letloc_rule (lrule labL)); [|done].
          destruct (lconcl labL) as [jL| | |] eqn:HjL; try done.
          apply (HasBnd_nonval t a0 labL jL Hv HlL HjL). intros v Hve. by rewrite Hve in HeL. }
        assert (Hfl : Flow t (MkBnd [] SIn) (MkBnd a0 SIn)) by exact (proj1 (sandwich t Hv Hcc lp_ExpClause (MkBnd a0 SIn) HBa)).
        destruct (lem_entry_follows_core (DD := DD) (FD := FD) t _ _ ρ0 E Hv lp_IsExpOrPat Hfl
          ltac:(by rewrite lp_BA, lp_theta)) as (l' & Ho' & Hseq & _).
        assert (Hoa' : ObsAt DD (judg_theta (tconcl t)) (BA t (MkBnd a0 SIn)) ρ0 (OLoc (MkLoc (ls n) ρ0))).
        { unfold BA. simpl. rewrite HJa. simpl. rewrite lp_theta.
          destruct (nodeJ_theta t a0 _ _ _ _ _ HJa) as (labA & HlA & HθA).
          pose proof (theta_grows (DD := DD) (FD := FD) t a0 labA Hv lp_IsExpOrPat HlA) as Hsub.
          rewrite HθA, lp_theta in Hsub.
          unfold ObsAt. apply (Observe_theta DD Θa Θ); [exact (Observe_theta_sub DD _ _ _ _ _ _ Hsub HE)|exact Hoa]. }
        pose proof (Observe_functional _ _ _ _ _ Ho' Hoa') as Hl'. injection Hl' as ->.
        apply rtc_inv_r in Hseq as [Heq|(x & _ & Hst)].
        { rewrite HEp in Heq. injection Heq as Heq. exact (Hdist n ltac:(lia) (eq_sym Heq)). }
        destruct Hst as (_ & _ & p1 & lab1 & v & Hl1 & _ & Hsf & _ & Hg1 & Hfv).
        destruct lab1 as [r1 [j1| | |]]; unfold StepFacts in Hsf; simpl in Hsf; try done.
        destruct (ej_e j1) as [| | | | | lb le1 e1 |] eqn:He1; destruct r1; simpl in Hsf; try done.
        1: { (* a constructor removed [L_n^{ρ₀}] from its output [N]: not re-added before [K] *)
          destruct Hsf as (_ & _ & Hout & _).
          assert (Hrn : rname_at t p1 = Some NDataR) by (unfold rname_at; by rewrite Hl1).
          pose proof (Gen_from_in_data t p1 v Hg1 Hrn) as ->.
          assert (HBo : BN t (MkBnd p1 SOut) = ac_N (ej_out j1))
            by (unfold BN; simpl; by rewrite (nodeJ_label t p1 _ _ Hl1 eq_refl)).
          assert (Hac : Flow t (MkBnd a0 SIn) (MkBnd c SIn))
            by exact (proj1 (sandwich_at t a0 (MkBnd c SIn) Hv Hcc HBa HBc ltac:(rewrite Hca; by eexists))).
          apply (free_not_reenter t Hv (MkLoc (ls n) ρ0) _ _ (Hfree ltac:(lia) n ltac:(lia))
            (Flow_trans _ _ _ _ Hfv Hac)); [by rewrite HBo|].
          rewrite HBNc. exact (HKN n (ls n) ltac:(lia) HPL). }
        (* a [letloc] binding [L_n]: refused, the atom occurring in the root [C] *)
        all: destruct Hsf as [Ha _];
          exact (Hfree ltac:(lia) n ltac:(lia) p1 _ _ (LetlocAt_of_label t p1 _ j1 _ _ _ Hl1 eq_refl eq_refl He1) (eq_sym Ha)).
    }
    (* [r < j]: the [j]-th link's traversal would start at [L_x^{ρ₀.(DC,j)}]'s unwritten cell *)
    assert (Hrj : r < j).
    { destruct (decide (r < j)) as [|Hge]; [done|exfalso].
      assert (HP : ∀ i, i ≤ j → P i) by (apply Hmain; lia).
      destruct (Hnur _ HN0) as (c0 & Hc0 & _). destruct (Hnur _ HN1) as (c1 & Hc1 & Hc1w).
      pose proof (MRes_child (DD := DD) (Θ := Θ) M Lx ρ0 (MkKey DC j) c0 c1 HM Hc0 Hc1) as Hκ.
      rewrite <-H0 in Hc0.
      destruct (proj_preserved (DD := DD) (Θ := Θ) St (tc_C G) M ρ0 DC j ls (j - 1) c0 c1 (proj2 HM) Hcr
        ltac:(intros i Hi1 Hi2; destruct (HP i ltac:(lia)) as (_ & _ & Hl); destruct (Hl Hi1) as (tt & Htt);
              exists i, tt; split; [lia|exact Htt])
        Hc0 Hκ (j - 1) ltac:(lia)) as (cj1 & Hcj1 & Hpj1).
      destruct (HP j ltac:(lia)) as (_ & _ & Hlj). destruct (Hlj Hj1) as (tt & Htt).
      pose proof (Hcr _ _ Htt) as Hre. inversion Hre; subst.
      match goal with H : MRes _ _ _ (MkLoc (ls (j - 1)) ρ0) ?a, Hp : proj ?a [_] = Some ?cj,
                      HV : VWF _ _ _ ?cj _ ?g |- _ =>
        rewrite <-(MRes_functional _ _ _ _ (proj2 HM) Hcj1 H) in Hp; rewrite Hpj1 in Hp; injection Hp as <-;
        destruct (vwf_curle _ _ _ _ _ HV) as [_ Hlt]; apply Hc1w; exact (vwf_written _ _ _ _ _ HV (cur_idx c1) ltac:(lia) Hlt)
      end. }
    split_and!.
    - intros i Hi. exact (proj1 (Hmain r ltac:(lia) ltac:(lia) i Hi)).
    - intros i Hi1 Hi. exact (proj2 (proj2 (Hmain r ltac:(lia) ltac:(lia) i Hi)) Hi1).
    - exact Hrj.
  Qed.
End live.

(** The chain root's witnessing sequence, indexed: [L_0 = root], …,
    [L_k = l], all at [l]'s position, each [C(L_ι)] an [advanceField] form
    from [L_{ι-1}]. *)
Lemma ChainRoot_seq C l r : ChainRoot C l r →
  loc_pos r = loc_pos l ∧
  ∃ (k : nat) (ls : nat → Atom), ls 0 = loc_atom r ∧ ls k = loc_atom l ∧
    ∀ i, 1 ≤ i → i ≤ k → ∃ K k' tt,
      C !! MkLoc (ls i) (loc_pos l) = Some (LAdvField (MkLoc (ls (i - 1)) (loc_pos l)) K k' tt).
Proof.
  induction 1 as [l Hl|l l' K k t r HC Hp Hr IH].
  - split; [done|]. exists 0, (λ _, loc_atom l). split_and!; [done|done|]. intros; lia.
  - destruct IH as (Hpr & k' & ls & H0 & Hk & Hlinks). rewrite Hp in Hpr, Hlinks. split; [done|].
    exists (S k'), (λ i, if decide (i ≤ k') then ls i else loc_atom l). simpl. split_and!.
    + first [done|case_decide; [done|lia]].
    + first [done|case_decide; [lia|done]|simpl; case_decide; [lia|done]].
    + intros i Hi1 Hi2. repeat case_decide; try lia.
      * apply Hlinks; lia.
      * assert (i = S k') as -> by lia. simpl in *. rewrite Nat.sub_0_r, Hk.
        exists K, k, t. destruct l, l'. simpl in *. subst. done.
Qed.

(** lem:live-prefix, as stated: ⊢data, a write log at the allocated
    positions, a clause-complete derivation of the expression judgment,
    its input [A] and [M] of their sorts, store well-formedness of its input
    components with [M] and [S], binder uniqueness and scope discipline;
    [E = A(ρ₀)], [L_x^{ρ₀} = root_C(E)], [L_x^{ρ₀}] and [L_x^{ρ₀.(DC,j)}]
    pending at the root input, [K] a T-DataConstructor at [c] with
    destination [L_x^{ρ₀}] consuming [L_x^{ρ₀.(DC,j)}] as its [j]-th
    factored field. Read: constraint realization, swf:nursery, swf:chains'
    use uniqueness, [M]'s sort; not ⊢data, the write log, [A]'s sort or
    binder uniqueness and scope. *)
Theorem lem_live_prefix DD FD t Θ G Ω e τ Ω' St M Lb Rb ρ0 DC j E Lx c :
  WfDecl DD → WLog (AllocPos DD Θ M) St →
  TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') →
  AOfSort DD Θ (ac_A Ω) → MWF DD Θ M →
  StoreWF DD Θ (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) M St →
  SinglyBoundAgainst e FD Lb Rb →
  ObsAt DD Θ (ac_A Ω) ρ0 (OLoc E) → ChainRoot (tc_C G) E (MkLoc Lx ρ0) →
  MkLoc Lx ρ0 ∈ ac_N Ω → MkLoc Lx (pos_extend ρ0 [MkKey DC j]) ∈ ac_N Ω →
  FieldConsumes DD t c (MkLoc Lx (pos_extend ρ0 [MkKey DC j])) (MkLoc Lx ρ0) (MkKey DC j) →
  ∀ r (ls : nat → Atom), ls 0 = Lx → ls r = loc_atom E →
    (∀ i, 1 ≤ i → i ≤ r → ∃ K' k tt,
       tc_C G !! MkLoc (ls i) ρ0 = Some (LAdvField (MkLoc (ls (i - 1)) ρ0) K' k tt)) →
    (∀ i, i ≤ r → MkLoc (ls i) ρ0 ∈ ac_N Ω) ∧
    (∀ i, 1 ≤ i → i ≤ r → ∃ tt, tc_C G !! MkLoc (ls i) ρ0 = Some (LAdvField (MkLoc (ls (i - 1)) ρ0) DC i tt)) ∧
    r < j.
Proof.
  intros _ _ Hv Hcc Hc _ HM Hswf _.
  destruct Hswf as (_ & Hcr & _ & Hnur & _ & _ & _ & (_ & Huse & _) & _).
  exact (live_prefix_core t Θ G Ω e τ Ω' Hv Hcc Hc St M HM Hcr Hnur Huse ρ0 DC j E Lx c).
Qed.
