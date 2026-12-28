(** * The ascent and the two-order refutation for the continuation's T-App value restriction

    lem:preservation-le's value restriction refuses an added entry naming,
    as its predecessor, a non-root position of a T-App's output family
    (the value-site argument, lem:preservation-le.proof.tex "Its value
    restriction …"). Two of its ingredients are proved here (Lean:
    [le_refute], [le_ascent], [Results/LEValueAscent.lean]); the
    call-output stability it also reads is SoCal.Results.CallOutputStable.

    - The two rules' pending facts at their own boundaries
      ([data_node_io], [app_node_io]): a T-DataConstructor's destination is
      in its input pending set and not in its output's; a T-App's output
      location likewise (its family's root position, [π'' = []]).
    - Out of a one-step node ([Gen_from_in_one], [flow_out_of_one]): its
      input boundary leads only to its output boundary.
    - The refutation ([le_refute]), both orders: a T-DataConstructor and a
      T-App at the same location on an atom no [letloc] binds, comparable
      in flow, cannot both stand. If the constructor comes first, the
      location left [N] at its output and is pending again at the call's
      input; if the call comes first, it left [N] at the call's output and
      is pending again at the constructor's input; non-reintroduction
      ([pending_back]) refutes both.
    - The ascent ([le_ascent]): from an actual T-DataConstructor on a
      branch [S_b] at a non-empty extension [ρ.π_v] of a base position
      [ρ], its destination pending at the root input, an actual
      T-DataConstructor on the same branch at [ρ] itself, with its address,
      destination, the root's observation at [ρ] and the root [C]'s chain
      root. One lem:claim-descends per key of [π_v], from the last key
      up: termination is the induction on the finite path; store
      invariants are read at the root only; the constructor found at each
      step is lem:claim-descends' own terminal consumer, not assumed. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Store Results.Store Syntax Names Envs Results.Envs
  Resolve Results.Resolve Traversal Deriv Results.Deriv Chains Results.Chains Typing Results.Typing Coherent
  Results.Coherent Admission Results.Admission Alloc Results.Alloc StoreWF Flow Results.Flow Results.ClaimFlow
  Results.ClaimDescends Results.ChainForward Results.LivePrefix Results.ClaimDescendsFull Results.RootAtom
  Results.AllocDomain Results.Nursery Results.CEnv Results.Weaken Results.CallOutputStable.

Section value_ascent.
  Context {DD : Decls} {FD : list FunDecl}.

  (** ** The two rules' pending facts *)

  Lemma data_node_io t c d : DestAt (DD := DD) t c d → d ∈ BN t (MkBnd c SIn) ∧ d ∉ BN t (MkBnd c SOut).
  Proof.
    intros (τs & Ls & Ls' & Θc & Γc & Σc & Cc & Ac & Nc & Uc & K & args & tc & Ac' & Nc' & Uc' & Hl & Hr).
    unfold BN, nodeJ. simpl. rewrite Hl. simpl. simpl in Hr. decompose [and] Hr.
    split; [assumption|]. intros Hin.
    match goal with H : ∀ x, x ∈ Nc' ↔ _ |- _ => apply H in Hin as (_ & Hne & _) end. done.
  Qed.

  Lemma app_node_io t pK ts xs ef ΘK GK ΩK f locs args τo ΩK' :
    TValid DD FD t →
    label_at t pK = Some (MkTLabel (RApp ts xs ef) (JExp (MkEJ ΘK GK ΩK (EApp f locs args) τo ΩK'))) →
    lty_loc τo ∈ BN t (MkBnd pK SIn) ∧ lty_loc τo ∉ BN t (MkBnd pK SOut).
  Proof.
    intros Hv Hl. assert (Hr : RuleConcl DD FD (MkTLabel (RApp ts xs ef) (JExp (MkEJ ΘK GK ΩK (EApp f locs args) τo ΩK')))).
    { unfold label_at in Hl. destruct (subtree_at t pK) as [[lab0 ks]|] eqn:Hs; [|done]. simpl in Hl. injection Hl as <-.
      eapply TValid_RuleConcl, TValid_subtree; done. }
    unfold BN, nodeJ. simpl. rewrite Hl. simpl. destruct GK as [Γ Σ C], ΩK as [A N U], ΩK' as [A' N' U'].
    unfold RuleConcl, Rule_App in Hr. simpl in Hr. decompose [and] Hr. simpl. split; [assumption|]. intros Hin.
    match goal with H : ∀ l, l ∈ N' ↔ _ |- _ => apply H in Hin as (_ & Hno) end.
    apply Hno. exists []. split; [apply PathOf_nil'|]. unfold pos_extend. rewrite app_nil_r. by destruct (lty_loc τo) as [? []].
  Qed.

  (** ** Out of a one-step node *)

  Lemma Gen_from_in_one t q z r : Gen t (MkBnd q SIn) z → rname_at t q = Some r → one_step r → z = MkBnd q SOut.
  Proof.
    intros H Hr Hone. inversion H as [p r0 Hr' Hos Hb|p r0 Hr' Hbr Hb Hb0|p r0 Hr' Hbr Hb Hb0|p Hr' Hb Hb0|p Hr' Hb0 Hb1
      |p Hr' Hb Hb1|p i Hr' Hi Hb Hbi|p i Hr' Hi Hb Hbi]; subst; try done.
    all: rewrite Hr in Hr'; injection Hr' as ->.
    all: try (repeat destruct Hbr as [Hbr|Hbr]); try subst; destruct Hone as [?|[?|[?|?]]]; discriminate.
  Qed.

  Lemma flow_out_of_one t q b r :
    Flow t (MkBnd q SIn) b → b ≠ MkBnd q SIn → rname_at t q = Some r → one_step r → Flow t (MkBnd q SOut) b.
  Proof.
    intros (Hb1 & Hb2 & H) Hne Hr Hone. inversion H as [|x y z Hxy Hyz]; subst; [done|].
    pose proof (Gen_from_in_one t q y r Hxy Hr Hone) as Hy. subst y.
    split_and!; [exact (proj2 (Gen_BndIn t _ _ Hxy))|done|done].
  Qed.

  Lemma rname_DestAt t c d : DestAt (DD := DD) t c d → rname_at t c = Some NDataR.
  Proof. intros (τs & Ls & Ls' & Θc & Γc & Σc & Cc & Ac & Nc & Uc & K & args & tc & Ac' & Nc' & Uc' & Hl & _).
    unfold rname_at. by rewrite Hl. Qed.

  (** ** The refutation, both orders *)

  Theorem le_refute t pK pC ts xs ef ΘK GK ΩK f locs args τo ΩK' :
    TValid DD FD t →
    label_at t pK = Some (MkTLabel (RApp ts xs ef) (JExp (MkEJ ΘK GK ΩK (EApp f locs args) τo ΩK'))) →
    DestAt (DD := DD) t pC (lty_loc τo) → FreeAtom t (loc_atom (lty_loc τo)) →
    Comparable t (MkBnd pC SIn) (MkBnd pK SIn) → False.
  Proof.
    intros Hv Hl Hd Hfree Hcmp.
    pose proof (rname_DestAt t pC _ Hd) as HrC.
    assert (HrK : rname_at t pK = Some NAppR) by (unfold rname_at; by rewrite Hl).
    assert (Hne : pC ≠ pK) by (intros ->; rewrite HrC in HrK; discriminate).
    destruct (data_node_io t pC _ Hd) as [HCin HCout].
    destruct (app_node_io t pK ts xs ef ΘK GK ΩK f locs args τo ΩK' Hv Hl) as [HKin HKout].
    destruct Hcmp as [Hf|Hf].
    - (* the constructor first: the location left N at its output, and is pending at the call's input *)
      assert (Hf' : Flow t (MkBnd pC SOut) (MkBnd pK SIn)).
      { apply (flow_out_of_one t pC _ NDataR Hf); [congruence|done|unfold one_step; tauto]. }
      apply HCout. exact (pending_back t _ _ _ Hv Hf' HKin Hfree).
    - (* the call first: the location left N at the call's output, and is pending at the constructor's input *)
      assert (Hf' : Flow t (MkBnd pK SOut) (MkBnd pC SIn)).
      { apply (flow_out_of_one t pK _ NAppR Hf); [congruence|done|unfold one_step; tauto]. }
      apply HKout. exact (pending_back t _ _ _ Hv Hf' HCin Hfree).
  Qed.

  (** ** The ascent *)

  Theorem le_ascent t Θ G Ω e τ Ω' St M Lb Rb Sb ρo E0 :
    WfDecl DD → WLog (AllocPos DD Θ M) St →
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') →
    AOfSort DD Θ (ac_A Ω) → MWF DD Θ M →
    StoreWF DD Θ (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) M St →
    SinglyBoundAgainst e FD Lb Rb → (∀ y, y ∈ ac_U Ω' → pos_path (loc_pos y) = []) →
    Branch t Sb → Observe DD Θ (ac_A Ω) (pos_region ρo) [] (OLoc E0) →
    ∀ πv p0 a0, πv ≠ [] →
      DestAt (DD := DD) t p0 (MkLoc a0 (pos_extend ρo πv)) →
      MkLoc a0 (pos_extend ρo πv) ∈ ac_N Ω → MkBnd p0 SIn ∈ Sb →
      ∃ cz z E, DestAt (DD := DD) t cz (MkLoc z ρo) ∧ MkBnd cz SIn ∈ Sb ∧
        ObsAt DD Θ (ac_A Ω) ρo (OLoc E) ∧ ChainRoot (tc_C G) E (MkLoc z ρo).
  Proof.
    intros Hwf Hlog Hv Hcc Hc Hsort HM Hswf Hsb Hout HSb HA0 πv.
    induction πv as [|κ πv' IH] using rev_ind; intros p0 a0 Hne Hd HN HS; [done|].
    remember (pos_extend ρo πv') as ρ0 eqn:Hρ0.
    assert (Hext : pos_extend ρo (πv' ++ [κ]) = pos_extend ρ0 [κ]).
    { subst ρ0. unfold pos_extend. simpl. by rewrite app_assoc. }
    rewrite Hext in Hd, HN.
    assert (HA0' : Observe DD Θ (ac_A Ω) (pos_region ρ0) [] (OLoc E0)) by (subst ρ0; exact HA0).
    destruct (lem_claim_descends DD FD t Θ G Ω e τ Ω' St M Lb Rb Sb ρ0 κ E0 a0 p0 Hwf Hlog Hv Hcc Hc Hsort HM Hswf
      Hsb Hout HA0' Hd HN HSb HS) as (n & ls & ks & cz & Hds & _).
    destruct Hds as (_ & _ & _ & _ & _ & _ & ((_ & HczS & _) & _ & _) & Hfc & HzN & E & HobsE & HcrE).
    assert (Hdz : DestAt (DD := DD) t cz (MkLoc (ls n) ρ0)).
    { destruct Hfc as (τs & Ls & Ls' & Θc & Γc & Σc & Cc & Ac & Nc & Uc & K & args & tc & Ac' & Nc' & Uc' & jj & Hdn & _).
      by eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _. }
    destruct (decide (πv' = [])) as [->|Hne'].
    - (* the last key: [ρ₀ = ρ] *)
      assert (Hρ : ρ0 = ρo) by (subst ρ0; unfold pos_extend; rewrite app_nil_r; by destruct ρo).
      rewrite Hρ in Hdz, HobsE, HcrE. exists cz, (ls n), E. split_and!; [done|done|exact HobsE|done].
    - (* further keys: ascend from [ρ₀] *)
      subst ρ0. exact (IH cz (ls n) Hne' Hdz HzN HczS).
  Qed.

  (** ** Closing: a constructor below the call's output, comparable with the call *)

  (** Lean's [le_close] ([Results/LEValueSite.lean]): a T-DataConstructor
      whose destination stands at the call's output position or below it,
      pending at the root input and comparable in flow with the call,
      cannot stand. At the output position itself it is [lout] and
      [le_refute] applies; below it, [le_ascent] climbs along a branch
      through both to a constructor at the output position, whose
      destination the root's observation there and the root [C]'s chain
      root identify with [lout] (call-output stability; the call's own
      [¬ InFieldLinks] premise, lifted to the root by lem:cenv). *)
  Theorem le_close t Θ G Ω e τ Ω' St M Lb Rb pK lout p0 a0 πv :
    WfDecl DD → WLog (AllocPos DD Θ M) St →
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') →
    AOfSort DD Θ (ac_A Ω) → MWF DD Θ M →
    StoreWF DD Θ (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) M St →
    SinglyBoundAgainst e FD Lb Rb → (∀ y, y ∈ ac_U Ω' → pos_path (loc_pos y) = []) →
    AppAt t pK lout → FreeAtom t (loc_atom lout) →
    DestAt (DD := DD) t p0 (MkLoc a0 (pos_extend (loc_pos lout) πv)) →
    MkLoc a0 (pos_extend (loc_pos lout) πv) ∈ ac_N Ω →
    Comparable t (MkBnd p0 SIn) (MkBnd pK SIn) → (πv ≠ [] ∨ a0 = loc_atom lout) → False.
  Proof.
    intros Hwf Hlog Hv Hcc Hc Hsort HM Hswf Hsb Hout Happ Hfree Hd HN Hcmp Hcase.
    pose proof Happ as (ts & xs & ef & ΘK & GK & ΩK & f & locs & args & τo & ΩK' & Hl & Hlo). subst lout.
    destruct (call_output_root (DD := DD) (FD := FD) t Θ G Ω e τ Ω' pK _ Hv Hcc Hc Happ Hfree) as [_ Hobs].
    destruct (decide (πv = [])) as [->|Hne].
    { (* at the output position: the destination is [lout] *)
      destruct Hcase as [|Ha0]; [done|]. subst a0.
      assert (Hdl : MkLoc (loc_atom (lty_loc τo)) (pos_extend (loc_pos (lty_loc τo)) []) = lty_loc τo).
      { unfold pos_extend. rewrite app_nil_r. by destruct (lty_loc τo) as [? []]. }
      rewrite Hdl in Hd. exact (le_refute t pK p0 ts xs ef ΘK GK ΩK f locs args τo ΩK' Hv Hl Hd Hfree Hcmp). }
    (* a branch through both *)
    destruct (proj1 (comparable_iff_branch t _ _) Hcmp) as (Sb & HSb & Hp0S & HKS).
    (* the root observes a location at the output region's root path *)
    set (ρo := loc_pos (lty_loc τo)).
    assert (HA0 : ∃ E0, Observe DD Θ (ac_A Ω) (pos_region ρo) [] (OLoc E0)).
    { destruct Hobs as (τR & HΘ & _ & [(_ & [=])|(fA & L & HR & _ & _)]).
      destruct (Hsort _ fA HR) as (τR2 & HΘ2 & Hdom). rewrite HΘ in HΘ2. injection HΘ2 as <-.
      destruct (proj2 (Hdom []) (PathOf_nil' τR)) as [L0 HL0].
      exists (MkLoc L0 (MkPos (pos_region ρo) [])), τR. split_and!; [done|apply PathOf_nil'|]. right. by exists fA, L0. }
    destruct HA0 as [E0 HA0].
    destruct (le_ascent t Θ G Ω e τ Ω' St M Lb Rb Sb ρo E0 Hwf Hlog Hv Hcc Hc Hsort HM Hswf Hsb Hout HSb HA0
      πv p0 a0 Hne Hd HN Hp0S) as (cz & z & E & Hdz & HczS & HobsE & HcrE).
    (* the observation is [lout]'s *)
    assert (HE : E = lty_loc τo).
    { pose proof (Observe_functional (DD := DD) (Θ := Θ) _ _ _ _ _ HobsE Hobs) as Heq. by injection Heq. }
    subst E.
    (* the root [C]'s chain root of [lout] is [lout] itself *)
    assert (Hnf : ¬ InFieldLinks (tc_C G) (lty_loc τo)).
    { intros (l' & K & j & t' & HC).
      assert (Hr : RuleConcl DD FD (MkTLabel (RApp ts xs ef) (JExp (MkEJ ΘK GK ΩK (EApp f locs args) τo ΩK')))).
      { unfold label_at in Hl. destruct (subtree_at t pK) as [[lab0 ks]|] eqn:Hs; [|done]. simpl in Hl. injection Hl as <-.
        eapply TValid_RuleConcl, TValid_subtree; done. }
      destruct GK as [ΓK ΣK CK], ΩK as [AK NK UK], ΩK' as [AK' NK' UK'].
      unfold RuleConcl, Rule_App in Hr. simpl in Hr. decompose [and] Hr.
      assert (HCK : CK !! lty_loc τo = Some (LAdvField l' K j t')).
      { apply (cenv_mono (DD := DD) (FD := FD) pK t (tc_C G) CK Hv); [by rewrite Hc|unfold nodeC; by rewrite Hl|exact HC]. }
      match goal with H : ¬ InFieldLinks CK (lty_loc τo) |- _ => apply H end. by eexists _, _, _, _. }
    pose proof (ChainRoot_functional _ _ _ _ HcrE (CR_base _ _ Hnf)) as Hz.
    rewrite Hz in Hdz.
    (* the climbed constructor and the call are on one branch, hence comparable *)
    assert (Hcmp' : Comparable t (MkBnd cz SIn) (MkBnd pK SIn)) by (destruct HSb as [[_ Hch] _]; by apply Hch).
    exact (le_refute t pK cz ts xs ef ΘK GK ΩK f locs args τo ΩK' Hv Hl Hdz Hfree Hcmp').
  Qed.
End value_ascent.
