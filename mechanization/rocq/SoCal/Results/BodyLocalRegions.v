(** * Allocation-region keys along a derivation (lem:body-local-regions)

    Both forms of the source lemma, over actual valid derivations, node
    occurrences tracked by address:
    - [child_keys]: one premise. The child's input keys are its parent's
      input keys, and the region the child's [Θ] adds to the parent's; that
      region is T-LetRegion's binder, which the body premise's input
      [A[R ↦ φ]] keys. Every other rule keeps the input key set: T-Let's
      second premise reads the first premise's output, whose keys are its
      input's ([alloc_io], lem:aenv-domain-grows, at a clause-complete first
      premise); the four [letloc] rules update an existing key; T-Case's
      scrutinee and clauses, T-Pattern's body and the value premises are
      read at the node's own input.
    - [node_keys] (the general form): at every address of a clause-complete
      derivation of an expression or clause judgment read at [Θ] with input
      [A], the node's input [A_k] keys [R₁] exactly when [A] does, or
      [R₁ ∉ dom Θ] and the node's own [Θ] keys [R₁]. Both directions.
    - [enclosing_letregions]: the regions a node's own [Θ] keys outside the
      root's [Θ] are exactly the binders of the T-LetRegion occurrences at
      strict ancestors of the node (on its address).
    - [node_keys_out]: the same characterization for the node's output
      [A]: a clause-complete subderivation's output keys are its input's
      ([lem_aenv_domain_grows]). A T-LetRegion node's own output drops its
      binder ([a_remove]); its body's output keys it. So the region a
      [letregion] adds is keyed exactly inside its body, inputs and outputs
      alike.
    - [lem_body_local_regions], [lem_body_local_regions_enclosing] (the
      function-body form): at a T-FunctionDef derivation whose body
      subderivation is clause-complete, every node of the body is read at an
      [A_k] keying [R₁] exactly when [R₁] is the scheme's result region, or
      [R₁ ∉ dom Θ] and the node's [Θ] keys it; equivalently, exactly when
      [R₁] is the result region or the binder of an enclosing [letregion].

    Only domains are compared: no two environments are equated because
    their domains agree, and nothing is assumed of the families' support.
    No configuration, store or binder-uniqueness hypothesis is read. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide
  Envs Results.Envs FinEnvs Names Results.Names Traversal Deriv Results.Deriv Chains Results.Chains
  Typing Results.Typing Results.AllocDomain Results.OutputAtoms Flow Results.Flow Traces Results.Traces
  Results.TraceMap Results.ClaimFlow Results.TraceDom.

Section keys.
  Context {DD : Decls} {FD : list FunDecl}.

  Local Ltac bad Hv := apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction.

  Lemma jin_IsExpOrPat J A : jin J = Some A → IsExpOrPat J.
  Proof. destruct J; simpl; done. Qed.

  (** [jin] is a function of the judgment. *)
  Lemma jin_det J A1 A2 : jin J = Some A1 → jin J = Some A2 → A1 = A2.
  Proof. intros -> [=]. done. Qed.

  (** A T-LetRegion's body is read at an input keying its binder, at
      [Θ[R ↦ τ_ann]]. *)
  Lemma lr_child_keyed lab ks i k R :
    TValid DD FD (RNode lab ks) → letregion_of lab = Some R → ks !! i = Some k →
    ∃ Ak, jin (tconcl k) = Some Ak ∧ is_Some (Ak !! R) ∧ is_Some (judg_theta (tconcl k) !! R).
  Proof.
    intros Hv HR Hk. destruct lab as [r J]. unfold letregion_of in HR. simpl in HR.
    destruct J as [[Θ [Γ Σ C] [A N U] e t [A' N' U']]| | |]; try discriminate. destruct e as [| | | | |R0 τa0 e0|]; try discriminate.
    injection HR as ->.
    destruct r as [| |ts xs ef|τs Ls Ls'|mid| |sc| |τs L0| | |A2 U2|Nb|Rp L]; try (bad Hv).
    apply adequacy_LetRegion in Hv as (_ & k' & -> & _ & H0). destruct i as [|i]; simpl in Hk; [|done].
    injection Hk as <-. apply ExpPrem_inv in H0 as (Gk & Ak & Nk & Uk & Ok & -> & _ & HA & _).
    apply insert_cases in HA as [_ HAc]. exists Ak. split; [done|]. split.
    - apply (eq_dom _ (<[R := Unstarted]> A)); [done|]. rewrite lookup_insert. by eexists.
    - simpl. rewrite lookup_insert. by eexists.
  Qed.

  (** *** One premise, both directions *)

  Theorem child_keys lab ks i k A :
    TValid DD FD (RNode lab ks) → ClauseComplete (RNode lab ks) → ks !! i = Some k →
    jin (lconcl lab) = Some A →
    ∃ Ak, jin (tconcl k) = Some Ak ∧
      ∀ R, is_Some (Ak !! R) ↔
        is_Some (A !! R) ∨ (judg_theta (lconcl lab) !! R = None ∧ is_Some (judg_theta (tconcl k) !! R)).
  Proof.
    intros Hv Hcc Hk Hin.
    destruct (inward_step lab ks i k A Hv Hcc Hk Hin) as (Ak & HAk & [Hsub _]).
    destruct (inward_dom lab ks i k A Hv Hcc Hk Hin) as (Ak' & HAk' & Hback).
    rewrite HAk in HAk'. injection HAk' as <-.
    exists Ak. split; [done|]. intros R. split.
    - intros HR. destruct (Hback R HR) as [H|[Hlr HΘ]]; [by left|right]. split; [done|].
      destruct (lr_child_keyed lab ks i k R Hv Hlr Hk) as (? & _ & _ & H). done.
    - intros [HR|[HΘ HΘk]].
      + apply elem_of_dom. apply Hsub. by apply elem_of_dom.
      + destruct (TValid_child_theta lab ks i k Hv Hk) as [Heq|(A2 & U2 & Θ & G & Ω & R0 & τa & e & t & Ω' & -> & Heq)].
        * rewrite Heq in HΘk. rewrite HΘ in HΘk. by destruct HΘk.
        * simpl in HΘ. rewrite Heq in HΘk. destruct (decide (R = R0)) as [->|Hne].
          -- destruct (lr_child_keyed _ ks i k R0 Hv eq_refl Hk) as (Ak' & HAk' & HR0 & _).
             rewrite HAk in HAk'. by injection HAk' as <-.
          -- rewrite lookup_insert_ne in HΘk by done. rewrite HΘ in HΘk. by destruct HΘk.
  Qed.

  (** *** [Θ] grows along addresses *)

  Lemma bl_theta_child lab ks i k :
    TValid DD FD (RNode lab ks) → IsExpOrPat (lconcl lab) → ks !! i = Some k →
    judg_theta (lconcl lab) ⊆ judg_theta (tconcl k) ∧ IsExpOrPat (tconcl k).
  Proof.
    intros Hv He Hk. split; [exact (child_theta_sub lab ks i k Hv He Hk)|].
    exact (TValid_child_expclause (DD := DD) (FD := FD) lab ks i k Hv He Hk).
  Qed.

  Lemma bl_theta_path t p s :
    TValid DD FD t → IsExpOrPat (tconcl t) → subtree_at t p = Some s →
    judg_theta (tconcl t) ⊆ judg_theta (tconcl s) ∧ IsExpOrPat (tconcl s).
  Proof.
    revert t. induction p as [|i p IH]; intros [lab ks] Hv He Hs; simpl in Hs.
    - injection Hs as <-. done.
    - destruct (ks !! i) as [k|] eqn:Hk; [|done]. simpl in Hs.
      destruct (bl_theta_child lab ks i k Hv He Hk) as [H1 H2].
      destruct (IH k (TValid_child _ _ _ _ Hv Hk) H2 Hs) as [H3 H4]. split; [|done]. by trans (judg_theta (tconcl k)).
  Qed.

  (** *** lem:body-local-regions, general form *)

  Theorem node_keys p : ∀ t s A,
    TValid DD FD t → ClauseComplete t → subtree_at t p = Some s → jin (tconcl t) = Some A →
    ∃ As, jin (tconcl s) = Some As ∧
      ∀ R, is_Some (As !! R) ↔
        is_Some (A !! R) ∨ (judg_theta (tconcl t) !! R = None ∧ is_Some (judg_theta (tconcl s) !! R)).
  Proof.
    induction p as [|i p IH]; intros [lab ks] s A Hv Hcc Hs Hin; simpl in Hs.
    - injection Hs as <-. exists A. split; [done|]. intros R. split; [by left|].
      intros [H|[H1 H2]]; [done|]. rewrite H1 in H2. by destruct H2.
    - destruct (ks !! i) as [k|] eqn:Hk; [|done]. simpl in Hs.
      destruct (child_keys lab ks i k A Hv Hcc Hk Hin) as (Ak & HAk & Hck).
      pose proof (TValid_child _ _ _ _ Hv Hk) as Hvk. pose proof (ClauseComplete_child _ _ _ _ Hcc Hk) as Hcck.
      destruct (IH k s Ak Hvk Hcck Hs HAk) as (As & HAs & Hks).
      exists As. split; [done|]. intros R.
      assert (He : IsExpOrPat (lconcl lab)) by exact (jin_IsExpOrPat _ _ Hin).
      destruct (bl_theta_child lab ks i k Hv He Hk) as [Hext Hek].
      destruct (bl_theta_path k p s Hvk Hek Hs) as [Hsub _].
      change (tconcl (RNode lab ks)) with (lconcl lab). rewrite Hks, Hck. split.
      + intros [[H|[H1 H2]]|[H1 H2]].
        * by left.
        * right. split; [done|]. destruct H2 as [τ Hτ]. exists τ. by eapply lookup_weaken.
        * right. split; [|done]. destruct (judg_theta (lconcl lab) !! R) as [τ|] eqn:Hτ; [|done].
          rewrite (lookup_weaken _ _ _ _ Hτ Hext) in H1. done.
      + intros [H|[H1 H2]]; [by left; left|].
        destruct (judg_theta (tconcl k) !! R) as [τ|] eqn:Hτ.
        * left. right. split; [done|]. by eexists.
        * right. by split.
  Qed.

  (** *** The added regions are the enclosing [letregion] binders *)

  Theorem enclosing_letregions p : ∀ t s R,
    TValid DD FD t → IsExpOrPat (tconcl t) → subtree_at t p = Some s →
    (judg_theta (tconcl t) !! R = None ∧ is_Some (judg_theta (tconcl s) !! R)) ↔
    ∃ q i r lab, p = q ++ i :: r ∧ label_at t q = Some lab ∧ letregion_of lab = Some R.
  Proof.
    induction p as [|i p IH]; intros [lab ks] s R Hv He Hs; simpl in Hs.
    - injection Hs as <-. split.
      + intros [H1 H2]. rewrite H1 in H2. by destruct H2.
      + intros (q & i & r & _ & Hp & _). apply (f_equal length) in Hp. rewrite length_app in Hp. simpl in Hp. lia.
    - destruct (ks !! i) as [k|] eqn:Hk; [|done]. simpl in Hs.
      pose proof (TValid_child _ _ _ _ Hv Hk) as Hvk.
      destruct (bl_theta_child lab ks i k Hv He Hk) as [Hext Hek].
      destruct (bl_theta_path k p s Hvk Hek Hs) as [Hsub _].
      change (tconcl (RNode lab ks)) with (lconcl lab). split.
      + intros [HΘ HΘs]. destruct (judg_theta (tconcl k) !! R) as [τ|] eqn:Hτ.
        * (* added at this step: the root is a T-LetRegion binding [R] *)
          destruct (TValid_child_theta lab ks i k Hv Hk) as [Heq|(A2 & U2 & Θ & G & Ω & R0 & τa & e & t & Ω' & -> & Heq)].
          -- rewrite Heq, HΘ in Hτ. done.
          -- simpl in HΘ. rewrite Heq in Hτ. destruct (decide (R = R0)) as [->|Hne].
             ++ exists [], i, p, (MkTLabel (RLetRegion A2 U2) (JExp (MkEJ Θ G Ω (ELetRegion R0 τa e) t Ω'))).
                split_and!; done.
             ++ rewrite lookup_insert_ne in Hτ by done. rewrite HΘ in Hτ. done.
        * destruct (proj1 (IH k s R Hvk Hek Hs) (conj Hτ HΘs)) as (q & j & r & labx & -> & Hl & Hlr).
          exists (i :: q), j, r, labx. split_and!; [done| |done].
          unfold label_at. simpl. rewrite Hk. simpl. exact Hl.
      + intros (q & j & r & lab' & Hp & Hl & Hlr).
        destruct q as [|i' q].
        * simpl in Hp. injection Hp as <- <-. unfold label_at in Hl. simpl in Hl. injection Hl as <-.
          destruct (letregion_valid (DD := DD) (FD := FD) lab ks R Hv Hlr) as [_ HΘ].
          destruct (lr_child_keyed lab ks i k R Hv Hlr Hk) as (_ & _ & _ & HΘk).
          split; [done|]. destruct HΘk as [τ Hτ]. exists τ. by eapply lookup_weaken.
        * simpl in Hp. injection Hp as <- Hp.
          unfold label_at in Hl. simpl in Hl. rewrite Hk in Hl. simpl in Hl.
          destruct (proj2 (IH k s R Hvk Hek Hs) (ex_intro _ q (ex_intro _ j (ex_intro _ r (ex_intro _ lab' (conj Hp (conj Hl Hlr)))))))
            as [HΘk HΘs].
          split; [|done]. destruct (judg_theta (lconcl lab) !! R) as [τ|] eqn:Hτ; [|done].
          rewrite (lookup_weaken _ _ _ _ Hτ Hext) in HΘk. done.
  Qed.

  (** The general form read through the enclosing binders. *)
  Corollary node_keys_enclosing t p s A :
    TValid DD FD t → ClauseComplete t → subtree_at t p = Some s → jin (tconcl t) = Some A →
    ∃ As, jin (tconcl s) = Some As ∧
      ∀ R, is_Some (As !! R) ↔
        is_Some (A !! R) ∨ ∃ q i r lab, p = q ++ i :: r ∧ label_at t q = Some lab ∧ letregion_of lab = Some R.
  Proof.
    intros Hv Hcc Hs Hin. destruct (node_keys p t s A Hv Hcc Hs Hin) as (As & HAs & Hk).
    exists As. split; [done|]. intros R. rewrite Hk.
    rewrite (enclosing_letregions p t s R Hv (jin_IsExpOrPat _ _ Hin) Hs). done.
  Qed.

  (** *** Outputs *)

  (** The node's output keys are its input's: the same characterization. *)
  Corollary node_keys_out t p s A :
    TValid DD FD t → ClauseComplete t → subtree_at t p = Some s → jin (tconcl t) = Some A →
    ∃ As As', jin (tconcl s) = Some As ∧ jout (tconcl s) = Some As' ∧
      ∀ R, (is_Some (As' !! R) ↔ is_Some (As !! R)) ∧
        (is_Some (As' !! R) ↔
          is_Some (A !! R) ∨ (judg_theta (tconcl t) !! R = None ∧ is_Some (judg_theta (tconcl s) !! R))).
  Proof.
    intros Hv Hcc Hs Hin. destruct (node_keys p t s A Hv Hcc Hs Hin) as (As & HAs & Hk).
    assert (Hout : ∃ As', jout (tconcl s) = Some As').
    { destruct (tconcl s) eqn:E; simpl in HAs; try done; by eexists. }
    destruct Hout as (As' & HAs').
    pose proof (lem_aenv_domain_grows s As As' (TValid_subtree _ _ _ Hv Hs) (ClauseComplete_subtree _ _ _ Hcc Hs) HAs HAs') as Hd.
    exists As, As'. split_and!; [done|done|]. intros R.
    assert (HR : is_Some (As' !! R) ↔ is_Some (As !! R)) by (rewrite <-!elem_of_dom; by rewrite Hd).
    split; [done|]. rewrite HR. apply Hk.
  Qed.

  (** At a T-LetRegion node: its binder is keyed throughout its body,
      outputs included, and dropped from the node's own output. *)
  Lemma letregion_exit Θ G A N U R τa e t A' N' U' A2 U2 ks :
    TValid DD FD (RNode (MkTLabel (RLetRegion A2 U2) (JExp (MkEJ Θ G (MkAlCtx A N U) (ELetRegion R τa e) t
      (MkAlCtx A' N' U')))) ks) →
    A' !! R = None ∧ ∃ k Ok, ks = [k] ∧ jout (tconcl k) = Some (ac_A Ok) ∧ AEnvEq (ac_A Ok) A2 ∧
      (ClauseComplete k → is_Some (ac_A Ok !! R)).
  Proof.
    intros Hv. apply adequacy_LetRegion in Hv as (Hr & k & -> & Hvk & H0). simpl in Hr.
    destruct Hr as (_ & _ & _ & _ & _ & HA' & _). split.
    - specialize (HA' R). unfold a_remove in HA'. rewrite lookup_delete in HA'.
      destruct (A' !! R); [done|done].
    - apply ExpPrem_inv in H0 as (Gk & Ak & Nk & Uk & Ok & Hck & _ & HA & _ & _ & HO).
      exists k, Ok. split_and!; [done|by rewrite Hck|apply HO|].
      intros Hcck. apply insert_cases in HA as [_ HAc].
      pose proof (lem_aenv_domain_grows k Ak (ac_A Ok) Hvk Hcck ltac:(by rewrite Hck) ltac:(by rewrite Hck)) as Hd.
      apply elem_of_dom. rewrite Hd. apply elem_of_dom. apply (eq_dom _ (<[R := Unstarted]> A)); [done|].
      rewrite lookup_insert. by eexists.
  Qed.
End keys.

(** ** The function-body form *)

Section body.
  Context {DD : Decls} {FD : list FunDecl}.

  (** A T-FunctionDef node: its one child is the body premise, read at
      [Θ], at [{R ↦ started(F_L)}] up to pointwise equality. *)
  Lemma fun_body t Θ fd :
    TValid DD FD t → tconcl t = JFun (MkFJ Θ fd) →
    ∃ Nb k A, t = RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) [k] ∧ TValid DD FD k ∧
      jin (tconcl k) = Some A ∧ judg_theta (tconcl k) = Θ ∧
      StartedOnly DD Θ (pos_region (loc_pos (lty_loc (sch_res (fd_scheme fd)))))
        (loc_atom (lty_loc (sch_res (fd_scheme fd)))) A.
  Proof.
    intros Hv Hc. destruct t as [[r J] ks]. unfold tconcl in Hc. simpl in Hc. subst J.
    destruct r as [| |ts xs ef|τs Ls Ls'|mid| |sc| |τs L0| | |A2 U2|Nb|R0 L];
      try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
    apply adequacy_FunDef in Hv as (_ & k & -> & Hvk & H0).
    apply ExpPrem_inv in H0 as (Gk & Ak & Nk & Uk & Ok & Hck & _ & HA & _).
    exists Nb, k, Ak. split_and!; [done|done|by rewrite Hck|by rewrite Hck|done].
  Qed.

  Lemma StartedOnly_keys Θ R L A R1 : StartedOnly DD Θ R L A → is_Some (A !! R1) ↔ R1 = R.
  Proof.
    intros (τR & _ & HA). split.
    - intros HR. pose proof (eq_dom _ _ R1 (symmetry HA)) as H. specialize (H HR).
      destruct (decide (R1 = R)) as [->|Hne]; [done|]. rewrite lookup_singleton_ne in H by done. by destruct H.
    - intros ->. apply (eq_dom _ {[R := Started (fam_const DD τR L)]}); [done|]. rewrite lookup_singleton. by eexists.
  Qed.

  (** lem:body-local-regions, the function-body form: every node of the
      body (address [0 :: p] of the T-FunctionDef derivation) is read at an
      [A_k] keying [R₁] exactly when [R₁] is the scheme's result region, or
      [R₁ ∉ dom Θ] and the node's own [Θ] keys [R₁]. *)
  Theorem lem_body_local_regions t Θ fd :
    TValid DD FD t → tconcl t = JFun (MkFJ Θ fd) → (∀ k, subtree_at t [0] = Some k → ClauseComplete k) →
    ∀ p s, subtree_at t (0 :: p) = Some s →
      ∃ As, jin (tconcl s) = Some As ∧
        ∀ R1, is_Some (As !! R1) ↔
          R1 = pos_region (loc_pos (lty_loc (sch_res (fd_scheme fd)))) ∨
          (Θ !! R1 = None ∧ is_Some (judg_theta (tconcl s) !! R1)).
  Proof.
    intros Hv Hc Hcc p s Hs. destruct (fun_body t Θ fd Hv Hc) as (Nb & k & A & -> & Hvk & HA & HΘ & HSO).
    simpl in Hs. specialize (Hcc k eq_refl).
    destruct (node_keys p k s A Hvk Hcc Hs HA) as (As & HAs & Hks).
    exists As. split; [done|]. intros R1. rewrite Hks, (StartedOnly_keys _ _ _ _ _ HSO), HΘ. done.
  Qed.

  (** The same, through the enclosing [letregion]s of the body: [R₁] is the
      result region, or the binder of a T-LetRegion occurrence at a strict
      ancestor (address [0 :: q], [q] a strict prefix of [p]). *)
  Theorem lem_body_local_regions_enclosing t Θ fd :
    TValid DD FD t → tconcl t = JFun (MkFJ Θ fd) → (∀ k, subtree_at t [0] = Some k → ClauseComplete k) →
    ∀ p s, subtree_at t (0 :: p) = Some s →
      ∃ As, jin (tconcl s) = Some As ∧
        ∀ R1, is_Some (As !! R1) ↔
          R1 = pos_region (loc_pos (lty_loc (sch_res (fd_scheme fd)))) ∨
          ∃ q i r lab, p = q ++ i :: r ∧ label_at t (0 :: q) = Some lab ∧ letregion_of lab = Some R1.
  Proof.
    intros Hv Hc Hcc p s Hs. destruct (fun_body t Θ fd Hv Hc) as (Nb & k & A & -> & Hvk & HA & HΘ & HSO).
    simpl in Hs. specialize (Hcc k eq_refl).
    destruct (node_keys_enclosing k p s A Hvk Hcc Hs HA) as (As & HAs & Hks).
    exists As. split; [done|]. intros R1. rewrite Hks, (StartedOnly_keys _ _ _ _ _ HSO). done.
  Qed.
End body.
