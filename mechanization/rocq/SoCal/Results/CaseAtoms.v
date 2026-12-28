(** * D-Case's interface stability, derived; the closed bridges

    - [case_atoms_fixed]: from a valid, clause-complete derivation of
      [case v of pats], every clause annotation atom of every clause is
      absent from the result type and from the shared output triple. This
      is [CaseAtomsFixed], which [dcase_bridge] takes as a
      hypothesis. The proof follows lem:preservation-ca's
      output/result argument:
      - T-Pattern's freshness puts the atom outside the clause's six inputs;
      - the clause's bound location enters [Σ], and [Σ] persists down the
        body ([sigma_grows]);
      - so no nested [letloc] binds the atom ([no_bind_sigma], lem:pinned).
        Nested clause binders add nothing to [N], [U] or [A]
        ([nursery_pattern]);
      - the atom is therefore absent from every node's inputs and outputs
        ([atom_prov]): the constructor and application destinations, which
        alone enter [U] and write [A] beyond the [letloc] rules, are
        required pending, and region insertion and removal carry no atom;
      - the result: inside the clause's [Σ] it is excluded by freshness
        and by the clause's result disequalities; outside it, it is an
        actual destination required pending ([result_dest]), which the
        previous point excludes.

      Output containment and result classification are kept apart, and
      neither assumes the conclusion or a reduct typing. Disjointness and
      [WfDecl] are not needed.
    - [dcase_bridge_closed]: [dcase_bridge] with [CaseAtomsFixed]
      discharged. It types the exact [osub] reduct at the redex's own
      result type and outputs.
    - [dcase_bridge_ctx]: in a context [E], at the actual node of the
      selected derivation that [E] addresses ([descent_node]).
    - [dcase_bridge_cfg]: at a configuration witness ([CfgWFAt]). All
      hypotheses come from the witness, and disjointness at the redex
      follows from swf:complete and swf:nursery ([lem_disjoint]).

    Full D-Case preservation is [Results/PreservationCA.v]; this file is its
    atom argument. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Results.Envs Resolve Traversal Deriv Results.Deriv Chains Typing Results.Typing Rename
  Results.Rename Subst Results.Subst CASubst Results.CASubst ValSubst Results.ValSubst OpSubst Results.OpSubst
  Prepare Results.Prepare Admission Coherent Results.Coherent Alloc StoreWF Dynamic Results.Dynamic AtomMap
  Results.AtomMap Results.AllocDomain Results.OutputAtoms Results.Inversion Results.Descent Results.CfgClause
  Results.SubstBridge Results.Nursery.

Lemma DestReq_in lab x : DestReq lab x → ∃ j, lconcl lab = JExp j ∧ x ∈ ac_N (ej_in j).
Proof. unfold DestReq. destruct (lrule lab), (lconcl lab) as [j| | |]; try done; intros [_ H]; by exists j. Qed.

Section atoms.
  Context {DD : Decls} {FD : list FunDecl}.

  (** Every clause annotation atom of a valid, clause-complete case
      derivation stays out of the case's result type and outputs. *)
  Theorem case_atoms_fixed tr Θ G Ω v pats t Ω' :
    TValid DD FD tr → ClauseComplete tr → tconcl tr = JExp (MkEJ Θ G Ω (ECase v pats) t Ω') →
    CaseAtomsFixed pats t Ω'.
  Proof.
    intros Hv Hcc Hc κ K bs eκ Hκ L HL. destruct G as [Γ Σ C].
    destruct (tinv_case tr _ _ _ _ _ _ _ Hv Hc) as (s & ks & Htr & _ & Hlen & _ & Hcl).
    destruct (lookup_lt_is_Some_2 ks (S κ)) as [kc Hkc]; [rewrite Hlen; apply lookup_lt_Some in Hκ; lia|].
    destruct (Hcl κ _ kc Hκ Hkc) as (Hvc & Hpc).
    apply PatPrem_inv in Hpc as (Gc & Ac & Nc & Uc & Oc & Hcc' & <- & HAc & <- & <- & HOc).
    destruct (tinv_pattern kc _ _ _ _ _ _ _ _ _ _ _ Hvc Hcc') as (kb & Hkc_eq & Hrp & Hvb & Hpb).
    apply ExpPrem_inv in Hpb as (Gb & Ab & Nb & Ub & Ob & Hcb & <- & HAb & <- & <- & HOb).
    assert (Hccb : ClauseComplete kb).
    { subst tr. pose proof (ClauseComplete_child _ ks (S κ) kc Hcc Hkc) as Hcckc. subst kc.
      exact (ClauseComplete_child _ [kb] 0 kb Hcckc eq_refl). }
    simpl in Hrp. destruct Hrp as (_ & Hfr & HndA & _ & Hneq & _).
    unfold binder_atoms in HL. apply elem_of_list_fmap in HL as (b & -> & Hb).
    apply elem_of_list_lookup in Hb as (h & Hh).
    destruct (Hfr h b Hh) as (_ & HfS & _ & HfA & HfN & HfU). simpl in HfS, HfA, HfN, HfU.
    set (Lb := loc_atom (lty_loc b.2)) in *.
    assert (Hep : IsExpOrPat (tconcl kb)) by (by rewrite Hcb).
    (* no nested [letloc] binds [Lb]: its location is in the body's [Σ] *)
    assert (Hnb : ¬ BindsIn kb Lb).
    { apply (no_bind_sigma kb Lb (lty_loc b.2) Hvb Hep); [|done].
      intros ? ? ? ? ? Hs. rewrite Hcb in Hs. simpl in Hs. injection Hs as <- <- <- <- <-. simpl.
      apply bind_locs_elem. right. by exists h, b. }
    (* [Lb] is in none of the body's inputs *)
    assert (Hin : ∀ Θ' G' Ω1 τ1 Ω1', JStat (tconcl kb) = Some (Θ', G', Ω1, τ1, Ω1') → NoAt Lb Ω1).
    { intros ? ? ? ? ? Hs. rewrite Hcb in Hs. simpl in Hs. injection Hs as <- <- <- <- <-.
      intros [Ho|[Ho|Ho]]; simpl in Ho.
      - apply HfA. by apply (AEnvOcc_proper _ _ _ HAb).
      - by apply HfN.
      - by apply HfU. }
    pose proof (atom_prov kb Lb Hvb Hccb Hep Hin Hnb) as Hall.
    split.
    - (* the result *)
      intros Hn. unfold lty_names in Hn. apply atom_loc_names in Hn.
      destruct (decide (lty_loc t ∈ bind_locs Σ bs)) as [Hin'|Hout].
      + apply bind_locs_elem in Hin' as [HinΣ|(h' & b' & Hb' & Heq)].
        * exact (fresh_loc_notin _ _ _ HfS (eq_sym Hn) HinΣ).
        * assert (Hhh : h' = h).
          { eapply NoDup_lookup; [exact HndA| |].
            - rewrite list_lookup_fmap, Hb'. simpl. reflexivity.
            - rewrite list_lookup_fmap, Hh. simpl. f_equal. rewrite <-Heq. exact Hn. }
          subst h'. rewrite Hh in Hb'. injection Hb' as <-. exact (Hneq h b Hh Heq).
      + destruct (result_dest kb Hvb Hccb Hep _ _ _ _ _ ltac:(by rewrite Hcb) Hout) as (p & lab & Hl & Hd).
        destruct (DestReq_in _ _ Hd) as (j & Hj & HxN).
        destruct j as [Θj Gj Ωj ej τj Ωj'].
        destruct (Hall p lab Hl Θj Gj Ωj τj Ωj' ltac:(by rewrite Hj)) as [Hn1 _]. apply Hn1.
        right; left. apply atom_locset. exists (lty_loc t). split; [done|]. by rewrite Hn.
    - (* the outputs *)
      intros Ho. pose proof (noat_root Lb kb _ _ _ _ _ Hall ltac:(by rewrite Hcb)) as HOb'. apply HOb'.
      eapply OutOcc_proper; [|exact Ho]. by rewrite HOc, HOb.
  Qed.
End atoms.

(** ** The closed D-Case bridges *)

Section bridges.
  Context (DD : Decls) (FD : list FunDecl).

  (** D-Case's typed bridge, with [CaseAtomsFixed] derived. *)
  Theorem dcase_bridge_closed Θ S M E Γ Σ C Ω ls pats t Ω' tr Θ' S' M' r' :
    WfDecl DD → TValid DD FD tr → ClauseComplete tr →
    tconcl tr = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ECase (VLoc ls) pats) t Ω') →
    (∀ y s, Γ !! y = Some s → lty_loc s ∈ Σ) →
    Grounded (MkTyCtx Γ Σ C) Ω M (fill E (ECase (VLoc ls) pats)) FD →
    BasicStep DD FD Θ S M E (ECase (VLoc ls) pats) Θ' S' M' r' →
    Θ' = Θ ∧ S' = S ∧
    ∃ Ls : list Loc,
      (∀ l, l ∈ Ls → FreshForTransition Θ S M E (ECase (VLoc ls) pats) FD (NAtom (loc_atom l)) ∧ is_Some (M' !! l)) ∧
      Typing DD FD (JExp (MkEJ Θ (MkTyCtx Γ (Σ ∪ list_to_set Ls) C) Ω r' t Ω')).
  Proof.
    intros Hwf Hv Hcc Hc HΓ Hgr Hs.
    exact (dcase_bridge DD FD Θ S M E Γ Σ C Ω ls pats t Ω' tr Θ' S' M' r' Hwf Hv Hcc Hc HΓ Hgr
      (case_atoms_fixed tr _ _ _ _ _ _ _ Hv Hcc Hc) Hs).
  Qed.

  (** In a context: the redex's judgment is the one at [E]'s address in
      the selected derivation, whose result and outputs the reduct
      keeps. *)
  Theorem dcase_bridge_ctx t Θ Γ Σ C Ω E ls pats τ Ω' S M Θ' S' M' r' :
    WfDecl DD → TValid DD FD t → ClauseComplete t →
    tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (fill E (ECase (VLoc ls) pats)) τ Ω') →
    (∀ y s, Γ !! y = Some s → lty_loc s ∈ Σ) →
    Grounded (MkTyCtx Γ Σ C) Ω M (fill E (ECase (VLoc ls) pats)) FD →
    BasicStep DD FD Θ S M E (ECase (VLoc ls) pats) Θ' S' M' r' →
    ∃ k Ω0 t0 Ω0', subtree_at t (ctx_addr E) = Some k ∧
      tconcl k = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω0 (ECase (VLoc ls) pats) t0 Ω0') ∧ AlCtxEq Ω0 Ω ∧
      Θ' = Θ ∧ S' = S ∧
      ∃ Ls : list Loc,
        (∀ l, l ∈ Ls → FreshForTransition Θ S M E (ECase (VLoc ls) pats) FD (NAtom (loc_atom l)) ∧ is_Some (M' !! l)) ∧
        Typing DD FD (JExp (MkEJ Θ (MkTyCtx Γ (Σ ∪ list_to_set Ls) C) Ω0 r' t0 Ω0')).
  Proof.
    intros Hwf Hv Hcc Hc HΓ Hgr Hs.
    destruct (descent_node E t Θ (MkTyCtx Γ Σ C) Ω (ECase (VLoc ls) pats) τ Ω' Hv Hc)
      as (k & Ω0 & t0 & Ω0' & Hk & Hvk & Hck & HΩ & _).
    assert (Hcck : ClauseComplete k) by (eapply ClauseComplete_subtree; [exact Hcc|exact Hk]).
    assert (Hgr0 : Grounded (MkTyCtx Γ Σ C) Ω0 M (fill E (ECase (VLoc ls) pats)) FD).
    { intros a Ha Hst. apply Hgr; [done|]. eapply StaticOcc_same; [|exact Hst]. by symmetry. }
    destruct (dcase_bridge_closed Θ S M E Γ Σ C Ω0 ls pats t0 Ω0' k Θ' S' M' r' Hwf Hvk Hcck Hck HΓ Hgr0 Hs)
      as (HΘ & HS & HT).
    by exists k, Ω0, t0, Ω0'.
  Qed.
End bridges.

(** At a configuration witness: every hypothesis is the witness's. The
    redex's complete and pending sets are disjoint (lem:disjoint, at
    swf:complete and swf:nursery). *)
Theorem dcase_bridge_cfg DD FD b Θ S M E ls pats τ t G Ω l Ω' Θ' S' M' r' :
  CfgWFAt DD FD b Θ S M (fill E (ECase (VLoc ls) pats)) τ t G Ω l Ω' →
  BasicStep DD FD Θ S M E (ECase (VLoc ls) pats) Θ' S' M' r' →
  ∃ k Ω0 t0 Ω0', subtree_at t (ctx_addr E) = Some k ∧
    tconcl k = JExp (MkEJ Θ G Ω0 (ECase (VLoc ls) pats) t0 Ω0') ∧ AlCtxEq Ω0 Ω ∧
    tc_S G ## ac_N Ω0 ∧ Θ' = Θ ∧ S' = S ∧
    ∃ Ls : list Loc,
      (∀ l, l ∈ Ls → FreshForTransition Θ S M E (ECase (VLoc ls) pats) FD (NAtom (loc_atom l)) ∧ is_Some (M' !! l)) ∧
      Typing DD FD (JExp (MkEJ Θ (MkTyCtx (tc_G G) (tc_S G ∪ list_to_set Ls) (tc_C G)) Ω0 r' t0 Ω0')).
Proof.
  intros Hw Hs. pose proof (CfgWFAt_clause_complete _ _ _ _ _ Hw) as Hcc.
  destruct Hw as (HG & Hv & Hc & _ & _ & Hgr & (_ & Hwf & Hswf & _) & _ & (_ & Hu & _ & _)).
  destruct Hswf as (Hcomp & _ & _ & Hnur & _).
  pose proof (lem_disjoint DD Θ S M _ _ Hu Hcomp Hnur) as Hd.
  destruct G as [Γ Σ C]. simpl in *. subst Γ.
  destruct (dcase_bridge_ctx DD FD t Θ ∅ Σ C Ω E ls pats (MkLTy τ l) Ω' S M Θ' S' M' r' Hwf Hv Hcc Hc
    ltac:(intros y s0 Hy; by rewrite lookup_empty in Hy) Hgr Hs)
    as (k & Ω0 & t0 & Ω0' & Hk & Hck & HΩ & HΘ & HS & HT).
  exists k, Ω0, t0, Ω0'. split_and!; try done. destruct HΩ as (_ & -> & _). done.
Qed.
