(** * Persistence of a nonroot consumable value without a consumption site
    (lem:stranded)

    The Rocq counterpart of Lean's [DNode.valuePremise_UC],
    [stranded_core] and [lem_stranded] ([Results/Stranded.lean]), on the
    boundary sets of [Results.ClaimFlow] ([BU], [BN]) and the [C] at an
    address ([nodeC], [Results.CEnv]).

    Contract (lem:stranded): let [t] be a valid, clause-complete derivation
    of an expression judgment or of T-Pattern's clause judgment whose
    output [U] stands wholly at the empty path. Then no judgment [J] of [t]
    (at an actual address, value premises included; its components its
    own) has [L_x^{ρ.κ}] in its output [U] while [L_x^ρ] is absent from its
    output [N] and its [C] records at [L_x^{ρ.κ}] neither an [advanceTags]
    nor an [after] form.

    - [valprem_out], [valprem_at]: a judgment with no boundaries is a value
      premise, whose output [U], output [N] and [C] are its parent's input
      ones, and the parent has boundaries.
    - [stranded_at]: the argument at a boundary [b]. The first consumer [C]
      of [L_x^{ρ.κ}] on a branch through [b]
      (cor:claim-removal-reader-first) has lem:claim-site's two sites. The
      factored-field site asks [C]'s destination [L_x^ρ] in [C]'s input
      [N], which lem:nonreintro keeps out from [b] to [In(C)]. The
      self-recursive chain site asks an [advanceTags] or [after] entry at
      the key [L_x^{ρ.κ}] of [C]'s [C]; by lem:cenv it is the root's (so
      at [b] too) or an enclosing [letloc]'s, whose binder's freshness
      (lem:pinned) excludes it unless [b] lies in its continuation, where
      the entry stands too.
    - [lem_stranded_core]: the conclusion, for an arbitrary key [κ] and
      without [⊢data]; [lem_stranded]: the TeX's form, at [R.π.(K,j)],
      with [⊢data] (unused).

    No global binder uniqueness, scope discipline or store
    well-formedness is used. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Decide Syntax Names Envs Results.Envs Traversal Deriv Results.Deriv
  Chains Typing Results.Typing Coherent Results.Coherent Results.AllocDomain Results.OutputAtoms Flow
  Results.Flow Results.Nursery Results.ClaimFlow Results.CEnv Results.CallDisjoint Results.StraddleBack.

Section stranded.
  Context {DD : Decls} {FD : list FunDecl}.

  (** ** Value premises *)

  (** A value premise is read at its parent's [G] and returns its
      parent's input [N] and [U]; the parent's subject is no value. *)
  Lemma valprem_out lab ks i k :
    TValid DD FD (RNode lab ks) → ks !! i = Some k → child_role lab i = RoleValuePrem →
    ∃ j Θk Gk Ωk τk Ωk', lconcl lab = JExp j ∧ (∀ v, ej_e j ≠ EVal v) ∧
      JStat (tconcl k) = Some (Θk, Gk, Ωk, τk, Ωk') ∧ Gk = ej_ty j ∧
      ac_N Ωk' = ac_N (ej_in j) ∧ ac_U Ωk' = ac_U (ej_in j).
  Proof.
    intros Hv Hk Hrole. shapes Hv; unfold child_role in Hrole; simpl in Hrole; try discriminate; try (case_decide; discriminate).
    - (* T-App *)
      apply adequacy_App in Hv as (_ & Hlen & Hks).
      destruct (lookup_lt_is_Some_2 args i) as [v Hvi]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
      destruct (Hks i v k Hvi Hk) as (_ & a & l' & _ & _ & Hp).
      apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & HG & _ & _ & _ & (_ & HN & HU)).
      eexists _, _, Gk, (MkAlCtx Ak Nk Uk), _, Ok. split_and!; [done| |by rewrite Hc|done|done|done].
      intros v' Hv'. simpl in Hv'. discriminate.
    - (* T-DataConstructor *)
      apply adequacy_Data in Hv as (_ & Hlen & Hks).
      destruct (lookup_lt_is_Some_2 args i) as [v Hvi]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
      destruct (Hks i v k Hvi Hk) as (_ & H1 & H2).
      assert (Hp : ∃ tk, ExpPrem Θ0 (eq G0) (AEnvEq (ac_A Ω0)) (eq (ac_N Ω0)) (eq (ac_U Ω0)) (EVal v) tk
        (AlCtxEq Ω0) (tconcl k)).
      { destruct (decide (i < num_factored τs (lty_ty t0))) as [Hlt|Hge].
        - destruct (H1 Hlt) as (τj & _ & Hp). by eexists.
        - destruct (H2 ltac:(lia)) as (a & _ & Hp). by eexists. }
      destruct Hp as [tk Hp].
      apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & HG & _ & _ & _ & (_ & HN & HU)).
      eexists _, _, Gk, (MkAlCtx Ak Nk Uk), _, Ok. split_and!; [done| |by rewrite Hc|done|done|done].
      intros v' Hv'. simpl in Hv'. discriminate.
    - (* T-Case's scrutinee *)
      case_decide as Hi; [subst i|discriminate].
      apply adequacy_Case in Hv as (_ & _ & (k0 & Hk0 & _ & Hp) & _). rewrite Hk in Hk0. injection Hk0 as <-.
      apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & HG & _ & _ & _ & (_ & HN & HU)).
      eexists _, _, Gk, (MkAlCtx Ak Nk Uk), _, Ok. split_and!; [done| |by rewrite Hc|done|done|done].
      intros v' Hv'. simpl in Hv'. discriminate.
  Qed.

  (** A judgment with no boundaries is a value premise: its output [U],
      output [N] and [C] are its parent's input ones, at a parent with
      boundaries. *)
  Lemma valprem_at t p lab Θj Gj Ωj τj Ωj' :
    TValid DD FD t → ExpClause (tconcl t) → label_at t p = Some lab →
    JStat (lconcl lab) = Some (Θj, Gj, Ωj, τj, Ωj') → ¬ HasBnd t p →
    ∃ q, HasBnd t q ∧ nodeC t q = Some (tc_C Gj) ∧ BU t (MkBnd q SIn) = ac_U Ωj' ∧
      BN t (MkBnd q SIn) = ac_N Ωj'.
  Proof.
    intros Hv HE Hl HJ Hnb. destruct p as [|i q _] using rev_ind; [by destruct Hnb; apply HasBnd_root|].
    unfold label_at in Hl. rewrite subtree_at_snoc in Hl.
    destruct (subtree_at t q) as [s|] eqn:Hs; simpl in Hl; [|done].
    destruct (rkids s !! i) as [k|] eqn:Hk; simpl in Hl; [|done]. injection Hl as Hl.
    assert (Hsk : subtree_at t (q ++ [i]) = Some k) by (rewrite subtree_at_snoc, Hs; done).
    pose proof (expclause_sub _ t k Hv HE Hsk) as HEk.
    assert (Hrole : child_role (rlabel s) i = RoleValuePrem).
    { destruct (decide (child_role (rlabel s) i = RoleValuePrem)) as [?|Hne]; [done|]. exfalso. apply Hnb. split.
      - exists (rlabel k). split; [unfold label_at; by rewrite Hsk|exact HEk].
      - rewrite role_at_snoc. unfold label_at. rewrite Hs. simpl. intros [= ?]. done. }
    destruct s as [labs ks]. simpl in Hk, Hrole.
    destruct (valprem_out labs ks i k (TValid_subtree _ _ _ Hv Hs) Hk Hrole)
      as (j & Θk & Gk & Ωk & τk & Ωk' & Hlj & Hnv & HJk & HG & HN & HU).
    unfold tconcl in HJk. rewrite Hl, HJ in HJk. injection HJk as <- <- <- <- <-.
    assert (HJq : JStat (tconcl (RNode labs ks)) = Some (ej_theta j, ej_ty j, ej_in j, ej_t j, ej_out j))
      by (unfold tconcl; simpl; by rewrite Hlj).
    exists q. split_and!.
    - apply (HasBnd_nonval t q labs j Hv); [unfold label_at; by rewrite Hs|done|done].
    - rewrite HG. apply (nodeC_of_nodeJ t q (ej_theta j) _ (ej_in j) (ej_t j) (ej_out j)).
      by rewrite (nodeJ_at t q _ Hs).
    - rewrite (BU_at t q _ SIn _ _ _ _ _ Hs HJq). simpl. by rewrite HU.
    - rewrite (BN_at t q _ SIn _ _ _ _ _ Hs HJq). simpl. by rewrite HN.
  Qed.

  (** ** The argument at a boundary *)

  (** lem:stranded at a boundary [MkBnd q sd] of [t], with [Cq] the [C] at
      [q]: [L_x^{ρ.κ}] in [U] there, [L_x^ρ] not in [N] there, and [Cq]
      recording at [L_x^{ρ.κ}] neither an [advanceTags] nor an [after]
      form. *)
  Theorem stranded_at t q sd Cq Lx ρ κ :
    TValid DD FD t → ClauseComplete t → ExpClause (tconcl t) →
    (∀ y, y ∈ BU t (MkBnd [] SOut) → pos_path (loc_pos y) = []) →
    HasBnd t q → nodeC t q = Some Cq →
    MkLoc Lx (pos_extend ρ [κ]) ∈ BU t (MkBnd q sd) → MkLoc Lx ρ ∉ BN t (MkBnd q sd) →
    (∀ l K, Cq !! MkLoc Lx (pos_extend ρ [κ]) ≠ Some (LAdvTags l K)) →
    (∀ lt, Cq !! MkLoc Lx (pos_extend ρ [κ]) ≠ Some (LAfter lt)) → False.
  Proof.
    intros Hv Hcc HE Hout Hq HqC HxU HyN HnT HnA.
    set (x := MkLoc Lx (pos_extend ρ [κ])) in *. set (b := MkBnd q sd) in *.
    assert (Hb : BndIn t b) by exact Hq.
    (* a branch through [b] *)
    destruct (proj1 (comparable_iff_branch t b b) (Comparable_refl t b Hb)) as (S & HS & HbS & _).
    pose proof HS as [[HSin HScmp] _].
    assert (Hpath : pos_path (loc_pos x) ≠ []).
    { subst x. simpl. intros Hn. apply app_eq_nil in Hn as [_ ?]. done. }
    assert (Hxr : x ∉ BU t (MkBnd [] SOut)) by (intros Hin; by apply Hpath, Hout).
    (* the first consumer after [b] (cor:claim-removal-reader-first) *)
    destruct (cor_claim_removal_reader_first (DD := DD) (FD := FD) t S b x Hv Hcc HE HS HbS HxU Hxr (or_intror Hpath))
      as (c & (Hcons & HciS & HcoS) & Hpc & _ & Hcont).
    destruct Hcons as ((sc & τs & Ls & Ls' & Hsc & Hrc) & Hxin & Hxout).
    pose proof (TValid_subtree _ _ _ Hv Hsc) as Hvc. destruct sc as [labc ksc]. simpl in Hrc.
    destruct (data_label labc ksc τs Ls Ls' Hvc Hrc) as (Θ0 & [Γc Σc Cc] & [Ac Nc Uc] & K & lC & args & τC
      & [Ac' Nc' Uc'] & ->).
    pose proof Hvc as Hvc'. apply adequacy_Data in Hvc' as (Hrd & _).
    assert (HJc : JStat (tconcl (RNode (MkTLabel (RData τs Ls Ls')
      (JExp (MkEJ Θ0 (MkTyCtx Γc Σc Cc) (MkAlCtx Ac Nc Uc) (EData K lC args) τC (MkAlCtx Ac' Nc' Uc')))) ksc)) =
      Some (Θ0, MkTyCtx Γc Σc Cc, MkAlCtx Ac Nc Uc, τC, MkAlCtx Ac' Nc' Uc')) by reflexivity.
    rewrite (BU_at t c _ SIn _ _ _ _ _ Hsc HJc) in Hxin. rewrite (BU_at t c _ SOut _ _ _ _ _ Hsc HJc) in Hxout.
    simpl in Hxin, Hxout.
    assert (HNc : BN t (MkBnd c SIn) = Nc) by (by rewrite (BN_at t c _ SIn _ _ _ _ _ Hsc HJc)).
    destruct (lem_claim_site DD τs Ls Ls' Θ0 Γc Σc Cc Ac Nc Uc K lC args τC Ac' Nc' Uc' x Hrd Hxin Hxout)
      as (Hsite & _ & HlN).
    pose proof Hrd as Hrd'. simpl in Hrd'.
    destruct Hrd' as (D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & D11 & D12 & D13 & D14 & D15 & D16 & D17
      & D18 & D19 & D20).
    destruct Hsite as [((jj & Hj1 & Hj2 & Hxeq) & _)|((tt & a & Hta & Hxeq & _) & _)].
    - (* the factored-field site: [C]'s destination is [L_x^ρ], kept out of [N] up to [In(C)] *)
      assert (HlC : lC = MkLoc Lx ρ).
      { subst x. injection Hxeq as Hat Hreg Hp. apply app_inj_tail in Hp as [Hp _].
        destruct lC as [aC [rC pC]], ρ as [r0 p0]. simpl in *. by subst. }
      apply (nonreintro_core (DD := DD) (FD := FD) t S b (MkBnd c SIn) (MkLoc Lx ρ) Hv HS HbS HyN
        (λ d Hd H1 H2, BU_occ t d x (Hcont d Hd H1 H2)) (MkBnd c SIn) HciS Hpc (Flow_refl _ _ (HSin _ HciS))).
      rewrite HNc, <-HlC. exact HlN.
    - (* the self-recursive chain site: [C]'s own entry at [x] is [advanceTags] or [after] *)
      assert (Hent : ∃ e, Cc !! x = Some e ∧ Cq !! x ≠ Some e).
      { pose proof (lookup_lt_Some _ _ _ Hta) as Htt. rewrite Hxeq. destruct tt as [|k].
        - destruct (D8 ltac:(lia)) as (a0 & am & Ha0 & _ & HC). rewrite Hta in Ha0. injection Ha0 as <-.
          eexists. split; [exact HC|]. rewrite <-Hxeq. apply HnT.
        - destruct (D9 (Datatypes.S k) ltac:(lia) ltac:(lia)) as (ak & ak1 & Hak & _ & HC). rewrite Hta in Hak.
          injection Hak as <-. eexists. split; [exact HC|]. rewrite <-Hxeq. apply HnA. }
      destruct Hent as (e & He & Hne). apply Hne.
      destruct (JC_of_ExpClause _ HE) as (C0 & H0).
      assert (HnC : nodeC t c = Some Cc) by (unfold nodeC, label_at; by rewrite Hsc).
      (* where the entry comes from (lem:cenv) *)
      destruct (cenv_decomp (DD := DD) (FD := FD) c t C0 Cc Hv H0 HnC x e He) as [Hroot|(a0 & r & labB & Hca0 & HlB & HeB)].
      + (* the root's: it stands at [q] too *)
        exact (cenv_mono q t C0 Cq Hv H0 HqC x e Hroot).
      + (* an enclosing binder's: its atom is fresh at its input *)
        pose proof HlB as HlB0. unfold label_at in HlB0.
        destruct (subtree_at t a0) as [sB|] eqn:HsB; [|done]. injection HlB0 as HlB0.
        pose proof (TValid_subtree _ _ _ Hv HsB) as HvB. destruct sB as [labB0 ksB]. simpl in HlB0. subst labB0.
        destruct (letloc_entry_fresh labB ksB x e HvB HeB) as (ΘB & GB & ΩB & τB & ΩB' & HjB & HfB).
        destruct HfB as (_ & _ & _ & _ & _ & HfU).
        assert (HbB : HasBnd t a0).
        { destruct (entry_LetlocAt t a0 labB x e HlB HeB) as (labB' & eB & ΘB' & GB' & ΩB0 & τB' & ΩB0' & HlB' & _ & HcB).
          eapply HasBnd_nonval; [exact Hv|exact HlB'|exact HcB|done]. }
        assert (HxB : x ∉ BU t (MkBnd a0 SIn)).
        { rewrite (BU_at t a0 _ SIn _ _ _ _ _ HsB HjB). simpl. by apply (fresh_loc_notin (loc_atom x)). }
        assert (Hca : a0 `prefix_of` c) by (exists (0 :: r); done).
        destruct (decide (a0 `prefix_of` q)) as [[r' ->]|Hnin].
        * destruct r' as [|k r''].
          -- (* [b] is a boundary of the binder itself *)
             subst b. rewrite app_nil_r in Hpc, HxU, Hq, HqC. destruct sd.
             ++ (* its input: [x] in [U] there, against freshness *)
                exfalso. exact (HxB HxU).
             ++ (* its output: [In(C)] lies inside the binder, before its output *)
                exfalso. destruct (sandwich_at (DD := DD) (FD := FD) t a0 (MkBnd c SIn) Hv Hcc HbB (HSin _ HciS) Hca)
                  as [_ Hco].
                pose proof (Flow_antisym t _ _ Hpc Hco) as Heq. discriminate.
          -- (* [b] lies in the binder's continuation, whose [C] holds the entry *)
             assert (k = 0) as ->.
             { pose proof HqC as Hk. unfold nodeC, label_at in Hk. rewrite subtree_at_app, HsB in Hk. simpl in Hk.
               destruct (ksB !! k) as [kk|] eqn:Hkk; [|done].
               pose proof (letloc_one_child labB ksB x e HvB HeB) as Hlen1. apply lookup_lt_Some in Hkk. lia. }
             apply (proj2 (lem_cenv (DD := DD) (FD := FD) t (a0 ++ 0 :: r'') C0 Cq Hv H0 HqC x e)). right.
             exists a0, r'', labB. split_and!; [done|unfold label_at; by rewrite HsB|done].
        * (* [b] outside the binder: its input lies on the branch, where [x] is in [U] *)
          exfalso. pose proof Hpc as (_ & _ & Hpc').
          destruct (rtc_enter t a0 b (MkBnd c SIn) Hpc' Hnin Hca) as (b' & Hpb & Hba & Hac).
          assert (HaS : MkBnd a0 SIn ∈ S) by (exact (branch_in_mem t S a0 (MkBnd c SIn) Hv Hcc HS HbB HciS Hca)).
          apply HxB, Hcont; [done|split_and!; [done|done|by eapply rtc_r]|split_and!; [done|by apply HSin|done]].
  Qed.

  (** ** lem:stranded *)

  (** lem:stranded, stronger: for an arbitrary key [κ] below an arbitrary
      position [ρ], and without [⊢data]. [J] is any judgment of [t], at an
      actual address [p] (value premises included), with its own
      components [Gj], [Ωj']. *)
  Theorem lem_stranded_core t Θ G Ω τ Ω' :
    TValid DD FD t → ClauseComplete t → JStat (tconcl t) = Some (Θ, G, Ω, τ, Ω') →
    (∀ y, y ∈ ac_U Ω' → pos_path (loc_pos y) = []) →
    ∀ p lab Θj Gj Ωj τj Ωj' Lx ρ κ, label_at t p = Some lab → JStat (lconcl lab) = Some (Θj, Gj, Ωj, τj, Ωj') →
      MkLoc Lx (pos_extend ρ [κ]) ∈ ac_U Ωj' → MkLoc Lx ρ ∉ ac_N Ωj' →
      (∀ l K, tc_C Gj !! MkLoc Lx (pos_extend ρ [κ]) ≠ Some (LAdvTags l K)) →
      (∀ lt, tc_C Gj !! MkLoc Lx (pos_extend ρ [κ]) ≠ Some (LAfter lt)) → False.
  Proof.
    intros Hv Hcc Hj Hout p lab Θj Gj Ωj τj Ωj' Lx ρ κ Hl HJ HxU HyN HnT HnA.
    assert (HE : ExpClause (tconcl t)) by (exact (JStat_ExpClause _ _ _ _ _ _ Hj)).
    assert (Hout' : ∀ y, y ∈ BU t (MkBnd [] SOut) → pos_path (loc_pos y) = []).
    { intros y Hy. rewrite (BU_root_out t Θ G Ω τ Ω' Hj) in Hy. by apply Hout. }
    destruct (decide (HasBnd t p)) as [Hb|Hnb].
    - (* a judgment with boundaries: its output boundary *)
      assert (Hnj : nodeJ t p = Some (Θj, Gj, Ωj, τj, Ωj')) by (unfold nodeJ; by rewrite Hl).
      apply (stranded_at t p SOut (tc_C Gj) Lx ρ κ Hv Hcc HE Hout' Hb (nodeC_of_nodeJ t p _ _ _ _ _ Hnj));
        [unfold BU; simpl; by rewrite Hnj|unfold BN; simpl; by rewrite Hnj|done|done].
    - (* a value premise: its parent's input boundary *)
      destruct (valprem_at t p lab Θj Gj Ωj τj Ωj' Hv HE Hl HJ Hnb) as (q & Hq & HqC & HU & HN).
      apply (stranded_at t q SIn (tc_C Gj) Lx ρ κ Hv Hcc HE Hout' Hq HqC); [by rewrite HU|by rewrite HN|done|done].
  Qed.

  (** lem:stranded (Persistence of a nonroot consumable value without a
      consumption site), at the source's hypotheses: [⊢data]; [t] a valid,
      clause-complete derivation of an expression judgment or of
      T-Pattern's clause judgment whose output [U] stands wholly at the
      empty path. No judgment [J] of [t] has [L_x^{R.π.(K,j)}] in its output
      [U] while [L_x^{R.π}] is absent from its output [N] and its [C]
      records at [L_x^{R.π.(K,j)}] neither an [advanceTags] nor an [after]
      form. [⊢data] is not used. *)
  Corollary lem_stranded t Θ G Ω τ Ω' :
    WfDecl DD → TValid DD FD t → ClauseComplete t → JStat (tconcl t) = Some (Θ, G, Ω, τ, Ω') →
    (∀ y, y ∈ ac_U Ω' → pos_path (loc_pos y) = []) →
    ∀ p lab Θj Gj Ωj τj Ωj' Lx R π K j, label_at t p = Some lab →
      JStat (lconcl lab) = Some (Θj, Gj, Ωj, τj, Ωj') →
      MkLoc Lx (MkPos R (π ++ [MkKey K j])) ∈ ac_U Ωj' → MkLoc Lx (MkPos R π) ∉ ac_N Ωj' →
      (∀ l K', tc_C Gj !! MkLoc Lx (MkPos R (π ++ [MkKey K j])) ≠ Some (LAdvTags l K')) →
      (∀ lt, tc_C Gj !! MkLoc Lx (MkPos R (π ++ [MkKey K j])) ≠ Some (LAfter lt)) → False.
  Proof.
    intros _ Hv Hcc Hj Hout p lab Θj Gj Ωj τj Ωj' Lx R π K j.
    exact (lem_stranded_core t Θ G Ω τ Ω' Hv Hcc Hj Hout p lab Θj Gj Ωj τj Ωj' Lx (MkPos R π) (MkKey K j)).
  Qed.
End stranded.
