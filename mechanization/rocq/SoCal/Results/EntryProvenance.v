(** * lem:entry-provenance (allocation-entry provenance between two boundaries)

    TeX: [main-fragments/results/lem-entry-provenance.tex] (+ [.proof.tex]).
    Lean: [Results/EntryProvenance.lean] ([WitnessSeq], [EntrySeq],
    [ProvSame], [ProvLetloc], [ProvCtor], [ProvCase.exclusive],
    [lem_entry_provenance_seq], [lem_entry_provenance]);
    [Findings/EntryProvenance.lean] (the exclusion read of [E'] is false).

    - [WitSeq t b b' ρ E ss E']: a witnessing sequence as the source states
      it. [ss] lists the replacements in order, each with the location it
      installs and the address of the rule producing it. Each is a
      def:aenv-replacement at that rule ([RepBy]), and the rule stands
      between [b] and [b']: [b ⪯ In(p) ⪯ b'], as in Lean's [WitnessStepAt].
      [EntryStep] ([SoCal.Results.EntryFollows]) asks more, that the edge
      the rule crosses end at or before [b']. Every [EntryStep] sequence is
      a [WitSeq] ([witseq_of_steps]), but a constructor standing at [b']
      itself produces a [WitSeq] step and no [EntryStep]. lem:call-order's
      item 4 names that case.
    - The classification ([prov_seq]) is of every [WitSeq], by its last
      replacement. Pairwise exclusion ([prov_exclusive]) is per sequence.
      Two sequences with one endpoint may fall in different cases
      ([SoCal.Examples.EntryProvenance]).
      - [ProvSame]: the sequence is empty and [E' = E].
      - [ProvLetloc]: the last replacement is produced by a [letloc] node
        (T-LetLoc-Advance-Tags, -After or -Advance-Field; T-LetLoc-Start
        replaces no entry) at an exhibited address between [b] and [b'],
        and [E'] is built on the atom it binds.
      - [ProvCtor]: the last replacement is produced by a
        T-DataConstructor at an exhibited address between [b] and [b'],
        with destination [L_d^{R.π_b}], [π_b] a prefix of [π], and
        [E' = L_d^{R.π}]. Where [π_b = π], [E'] is the destination itself.
        Where [π_b] is a strict prefix ([CtorDeep]):
        - [R.π] lies in the descendant set below [R.π_b], at the node's
          [Θ] and at the root's;
        - the rule's own write block covers [R.π] and its own read does not;
        - every trace of the constructor's own subderivation writes [R.π]
          and reads it nowhere.

        Its [A] premise reads only [R.π_b], and its value premises carry no
        allocation event. Nothing is said about reads at [R.π] elsewhere in
        [t].
    - [lem_entry_provenance]: the source's statement, with observations at
      the root's [Θ]. A witnessing sequence exists ([lem_entry_follows]),
      and every one is classified, with exclusion. Clause-completeness is
      read only through [lem_entry_follows]'s statement, which does not use
      it. No call occurrence, store invariant or pending set enters. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Syntax Decide Names Envs Results.Envs Deriv Results.Deriv
  Chains Typing Results.Typing Coherent Results.Coherent Results.AllocDomain Flow Results.Flow Results.Nursery
  Results.OutputAtoms Results.ClaimFlow Results.NurseryClear Traces Results.EntryFollows.

(** ** Witnessing sequences *)

Section seq.
  Context (DD : Decls).

  (** One replacement: [s.1] replaces [l'] at [ρ], produced by the rule at
      [s.2], which stands between [K] and [K']. *)
  Definition WitStep (t : rtree TLabel) (K K' : Bnd) (ρ : Pos) (l' : Loc) (s : Loc * NodeAddr) : Prop :=
    loc_pos s.1 = ρ ∧ loc_pos l' = ρ ∧ ∃ lab, label_at t s.2 = Some lab ∧ RepBy DD ρ l' s.1 lab ∧
      Flow t K (MkBnd s.2 SIn) ∧ Flow t (MkBnd s.2 SIn) K'.

  Fixpoint WitSeq (t : rtree TLabel) (K K' : Bnd) (ρ : Pos) (l : Loc) (ss : list (Loc * NodeAddr)) (l' : Loc) : Prop :=
    match ss with
    | [] => l' = l
    | s :: ss' => WitStep t K K' ρ l s ∧ WitSeq t K K' ρ s.1 ss' l'
    end.

  Lemma WitSeq_app t K K' ρ l ss1 ss2 l' :
    WitSeq t K K' ρ l (ss1 ++ ss2) l' ↔ ∃ m, WitSeq t K K' ρ l ss1 m ∧ WitSeq t K K' ρ m ss2 l'.
  Proof.
    revert l. induction ss1 as [|s ss1 IH]; intros l; simpl.
    - split; [intros H; by exists l|]. by intros (m & -> & H).
    - rewrite IH. split; [intros (H1 & m & H2 & H3); exists m; done|intros (m & (H1 & H2) & H3); split; [done|by exists m]].
  Qed.

  Lemma WitSeq_snoc t K K' ρ l ss s l' :
    WitSeq t K K' ρ l (ss ++ [s]) l' ↔ ∃ m, WitSeq t K K' ρ l ss m ∧ WitStep t K K' ρ m s ∧ l' = s.1.
  Proof.
    rewrite WitSeq_app. simpl. split; intros (m & H1 & H2); exists m; [|done]. by destruct H2 as [? ->].
  Qed.
End seq.

Section follows.
  Context {DD : Decls}.

  (** Every sequence lem:entry-follows supplies is a witnessing sequence. *)
  Lemma witseq_of_steps t K K' ρ l l' :
    rtc (EntryStep (DD := DD) t K K' ρ) l l' → ∃ ss, WitSeq DD t K K' ρ l ss l'.
  Proof.
    induction 1 as [l|l m l' Hs _ (ss & IH)]; [by exists []|].
    destruct Hs as (H1 & H2 & p & lab & v & Hl & Hr & _ & HK & Hg & Hv).
    exists ((m, p) :: ss). split; [|done]. split_and!; [done|done|]. exists lab. split_and!; [done|done|done|].
    eapply Flow_trans; [|exact Hv]. destruct (Gen_BndIn _ _ _ Hg) as [Hb1 Hb2].
    split_and!; [done|done|]. by apply rtc_once.
  Qed.
End follows.

(** ** The three cases *)

(** A constructor node's destination. *)
Definition data_dest (lab : TLabel) : option Loc :=
  match lconcl lab with JExp j => match ej_e j with EData _ ld _ => Some ld | _ => None end | _ => None end.

Section cases.
  Context (DD : Decls).

  Definition ProvSame (E E' : Loc) (ss : list (Loc * NodeAddr)) : Prop := ss = [] ∧ E' = E.

  (** The replacing [letloc] rules: T-LetLoc-Start replaces no entry. *)
  Definition RepLetlocAt (t : rtree TLabel) (p : NodeAddr) : Prop :=
    ∃ lab, label_at t p = Some lab ∧
      (rule_name (lrule lab) = NTagsR ∨ rule_name (lrule lab) = NAfterR ∨ rule_name (lrule lab) = NFieldR).

  Definition ProvLetloc (t : rtree TLabel) (K K' : Bnd) (E' : Loc) (ss : list (Loc * NodeAddr)) : Prop :=
    ∃ p l le, last ss = Some (E', p) ∧ LetlocAt t p l le ∧ loc_atom E' = loc_atom l ∧
      Flow t K (MkBnd p SIn) ∧ Flow t (MkBnd p SIn) K' ∧ RepLetlocAt t p.

  (** The strict-prefix facts at the constructor [lab] at [p], destination
      [ld], replaced position [ρ], root [Θr]. *)
  Definition CtorDeep (t : rtree TLabel) (p : NodeAddr) (lab : TLabel) (ld : Loc) (Θr : Theta) (ρ : Pos) : Prop :=
    DescAt DD (judg_theta (lconcl lab)) (loc_pos ld) (pos_path ρ) ∧ DescAt DD Θr (loc_pos ld) (pos_path ρ) ∧
    OwnWrite DD lab ρ ∧ ¬ OwnRead DD lab ρ ∧
    ∀ s tr, subtree_at t p = Some s → IsTrace DD s tr → writes ρ tr ∧ ERead ρ ∉ kproj ρ tr.

  Definition ProvCtor (t : rtree TLabel) (K K' : Bnd) (Θr : Theta) (ρ : Pos) (E' : Loc) (ss : list (Loc * NodeAddr))
      : Prop :=
    ∃ p lab ld, last ss = Some (E', p) ∧ label_at t p = Some lab ∧ rule_name (lrule lab) = NDataR ∧
      data_dest lab = Some ld ∧ E' = MkLoc (loc_atom ld) ρ ∧ pos_region (loc_pos ld) = pos_region ρ ∧
      pos_path (loc_pos ld) `prefix_of` pos_path ρ ∧
      (loc_pos ld = ρ → E' = ld) ∧
      (loc_pos ld ≠ ρ → CtorDeep t p lab ld Θr ρ) ∧
      Flow t K (MkBnd p SIn) ∧ Flow t (MkBnd p SIn) K'.

  (** "Exactly one", of one sequence. *)
  Definition ProvClass (t : rtree TLabel) (K K' : Bnd) (Θr : Theta) (ρ : Pos) (E E' : Loc) ss : Prop :=
    (ProvSame E E' ss ∨ ProvLetloc t K K' E' ss ∨ ProvCtor t K K' Θr ρ E' ss) ∧
    ¬ (ProvSame E E' ss ∧ ProvLetloc t K K' E' ss) ∧ ¬ (ProvSame E E' ss ∧ ProvCtor t K K' Θr ρ E' ss) ∧
    ¬ (ProvLetloc t K K' E' ss ∧ ProvCtor t K K' Θr ρ E' ss).

  Lemma prov_exclusive t K K' Θr ρ E E' ss :
    ¬ (ProvSame E E' ss ∧ ProvLetloc t K K' E' ss) ∧ ¬ (ProvSame E E' ss ∧ ProvCtor t K K' Θr ρ E' ss) ∧
    ¬ (ProvLetloc t K K' E' ss ∧ ProvCtor t K K' Θr ρ E' ss).
  Proof.
    split_and!.
    - intros [[-> _] (p & _ & _ & H & _)]. discriminate H.
    - intros [[-> _] (p & _ & _ & H & _)]. discriminate H.
    - intros [(p & l & le & H1 & (lab & e & Θ & G & Ω & τ & Ω' & Hl & Hrl & _) & _)
              (p' & lab' & ld & H1' & Hl' & Hn & _)].
      rewrite H1 in H1'. injection H1' as <-. rewrite Hl in Hl'. injection Hl' as <-.
      destruct (lrule lab); done.
  Qed.
End cases.

(** ** The constructor's own events *)

Section ctor.
  Context (DD : Decls).

  Lemma own_block_data τs Ls Ls' Θn G Ω K ld args τ Ω' :
    own_block DD (MkTLabel (RData τs Ls Ls') (JExp (MkEJ Θn G Ω (EData K ld args) τ Ω'))) =
    [BRead (loc_pos ld); BWrite (desc_set DD Θn (loc_pos ld))].
  Proof. done. Qed.

  (** A T-DataConstructor node's traces are its own block. *)
  Lemma data_traces lab ks tr : rule_name (lrule lab) = NDataR → IsTrace DD (RNode lab ks) tr → tr = own_block DD lab.
  Proof.
    intros Hn Ht. inversion Ht; subst; try done;
      repeat match goal with H : _ |- _ => rewrite Hn in H end;
      unfold prefix_rule in *; repeat match goal with H : _ ∨ _ |- _ => destruct H end; discriminate.
  Qed.

  (** At a strict descendant of the destination's position, the block
      writes and does not read. *)
  Lemma data_block_deep Θn ld ρ :
    loc_pos ld ≠ ρ → pos_region ρ = pos_region (loc_pos ld) → DescAt DD Θn (loc_pos ld) (pos_path ρ) →
    writes ρ [BRead (loc_pos ld); BWrite (desc_set DD Θn (loc_pos ld))] ∧
    ERead ρ ∉ kproj ρ [BRead (loc_pos ld); BWrite (desc_set DD Θn (loc_pos ld))].
  Proof.
    intros Hne Hr HD.
    assert (Hw : desc_set DD Θn (loc_pos ld) ρ = true) by (unfold desc_set; by apply bool_decide_eq_true).
    unfold writes, kproj. simpl. rewrite decide_False by done. rewrite Hw. simpl. split; [set_solver|set_solver].
  Qed.
End ctor.

(** ** The classification of one sequence *)

Section classify.
  Context {DD : Decls} {FD : list FunDecl}.

  (** The last replacement, read off its producing rule. *)
  Lemma classify_step t K K' ρ m E' p :
    TValid DD FD t → IsExpOrPat (tconcl t) → is_Some (judg_theta (tconcl t) !! pos_region ρ) →
    WitStep DD t K K' ρ m (E', p) →
    (∃ l le, LetlocAt t p l le ∧ loc_atom E' = loc_atom l ∧ Flow t K (MkBnd p SIn) ∧ Flow t (MkBnd p SIn) K' ∧
       RepLetlocAt t p) ∨
    (∃ lab ld, label_at t p = Some lab ∧ rule_name (lrule lab) = NDataR ∧ data_dest lab = Some ld ∧
       E' = MkLoc (loc_atom ld) ρ ∧ pos_region (loc_pos ld) = pos_region ρ ∧ pos_path (loc_pos ld) `prefix_of` pos_path ρ ∧
       (loc_pos ld = ρ → E' = ld) ∧ (loc_pos ld ≠ ρ → CtorDeep DD t p lab ld (judg_theta (tconcl t)) ρ) ∧
       Flow t K (MkBnd p SIn) ∧ Flow t (MkBnd p SIn) K').
  Proof.
    intros Hv HE [τ0 HΘ0] (HE' & Hm & lab & Hl & Hr & HK & HK'). simpl in *.
    assert (Hsub : judg_theta (tconcl t) ⊆ judg_theta (lconcl lab)) by (by eapply (theta_grows (DD := DD) (FD := FD))).
    assert (Hs : ∃ ks, subtree_at t p = Some (RNode lab ks)).
    { unfold label_at in Hl. destruct (subtree_at t p) as [[lab0 ks]|]; [|done]. simpl in Hl. injection Hl as ->. by exists ks. }
    destruct Hs as [ks Hs].
    destruct lab as [r [[Θn G Ω e τ Ω']| | |]]; unfold RepBy in Hr; simpl in Hr; try contradiction.
    destruct e as [v|f locs args|Kc ld args|x0 t0 e1 e2|lb le e0|R0 τ1 e0|v pats];
      try (destruct r; simpl in Hr; contradiction).
    - (* T-DataConstructor *)
      destruct r as [| | |τs Ls Ls'| | | | | | | | | |]; simpl in Hr; try contradiction.
      right. exists (MkTLabel (RData τs Ls Ls') (JExp (MkEJ Θn G Ω (EData Kc ld args) τ Ω'))), ld.
      split_and!; [done|done|done| | | | | |done|done].
      all: destruct Hr as [(Hp & Ha & _)|(Ha & Hreg & (π1 & Hπ1 & Hpath) & HD & _)].
      + destruct E' as [a q], ld as [b q']. simpl in *. by subst.
      + destruct E' as [a q]. simpl in *. by subst.
      + by rewrite Hp.
      + done.
      + rewrite Hp. done.
      + exists π1. done.
      + intros _. destruct E' as [a q], ld as [b q']. simpl in *. by subst.
      + intros Hp'. exfalso. apply Hπ1. rewrite <-Hp' in Hpath. apply (f_equal length) in Hpath.
        rewrite length_app in Hpath. destruct π1; [done|simpl in Hpath; lia].
      + intros Hne. exfalso. apply Hne. destruct ρ as [R π], ld as [b [Rb πb]]. simpl in *. by subst.
      + intros Hne. split_and!.
        * exact HD.
        * destruct HD as (τR & HΘn & Hd). exists τR. split; [|done]. rewrite Hreg in HΘn |- *.
          pose proof (lookup_weaken _ _ _ _ HΘ0 Hsub) as Hn. simpl in Hn. rewrite HΘn in Hn. injection Hn as ->. done.
        * exists (desc_set DD Θn (loc_pos ld)). rewrite own_block_data. split; [set_solver|]. unfold desc_set.
          apply bool_decide_eq_true.
          split; [done|exact HD].
        * unfold OwnRead. rewrite own_block_data, elem_of_cons. intros [[= Heq]|Hin]; [by apply Hne|].
          apply elem_of_list_singleton in Hin. discriminate.
        * intros s tr Hs' Ht. rewrite Hs in Hs'. injection Hs' as <-.
          apply (data_traces DD) in Ht; [|done]. subst tr. rewrite own_block_data.
          by apply data_block_deep.
    - (* the [letloc] rules *)
      left. destruct le as [Rs τs0|la K0|ta|la K0 jj t0]; destruct r; simpl in Hr; try contradiction.
      + exists lb, (LAdvTags la K0). split_and!; [|by destruct Hr as [(_ & H & _)|(H & _)]|done|done|].
        * by eapply LetlocAt_of.
        * eexists. split; [exact Hl|by left].
      + exists lb, (LAfter ta). split_and!; [|by destruct Hr as [(_ & H & _)|(H & _)]|done|done|].
        * by eapply LetlocAt_of.
        * eexists. split; [exact Hl|by right; left].
      + exists lb, (LAdvField la K0 jj t0). split_and!; [|by destruct Hr as (_ & H & _)|done|done|].
        * by eapply LetlocAt_of.
        * eexists. split; [exact Hl|by right; right].
  Qed.

  (** lem:entry-provenance's classification of one witnessing sequence. *)
  Theorem prov_seq t K K' ρ E E' ss :
    TValid DD FD t → IsExpOrPat (tconcl t) → is_Some (judg_theta (tconcl t) !! pos_region ρ) →
    WitSeq DD t K K' ρ E ss E' → ProvClass DD t K K' (judg_theta (tconcl t)) ρ E E' ss.
  Proof.
    intros Hv HE HΘ Hss. split; [|apply prov_exclusive].
    destruct ss as [|s0 ss0] using rev_ind; [left; split; [done|exact Hss]|]. clear IHss0.
    apply WitSeq_snoc in Hss as (m & _ & Hst & ->). destruct s0 as [l p]. simpl.
    assert (Hlast : last (ss0 ++ [(l, p)]) = Some (l, p)) by apply last_snoc.
    destruct (classify_step t K K' ρ m l p Hv HE HΘ Hst)
      as [(l0 & le & H1 & H2 & H3 & H4 & H5)|(lab & ld & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10)].
    - right; left. by exists p, l0, le.
    - right; right. by exists p, lab, ld.
  Qed.

  (** lem:entry-provenance. *)
  Theorem lem_entry_provenance t b b' ρ E E' :
    TValid DD FD t → ClauseComplete t → ExpClause (tconcl t) → Flow t b b' →
    ObsAt DD (judg_theta (tconcl t)) (BA t b) ρ (OLoc E) → ObsAt DD (judg_theta (tconcl t)) (BA t b') ρ (OLoc E') →
    (∃ ss, WitSeq DD t b b' ρ E ss E') ∧
    ∀ ss, WitSeq DD t b b' ρ E ss E' → ProvClass DD t b b' (judg_theta (tconcl t)) ρ E E' ss.
  Proof.
    intros Hv Hcc HE Hf Ho Ho'.
    assert (HE' : IsExpOrPat (tconcl t)) by (destruct (tconcl t); done).
    assert (HΘ : is_Some (judg_theta (tconcl t) !! pos_region ρ)) by (destruct Ho' as (τR & HR & _); by exists τR).
    split.
    - destruct (lem_entry_follows (DD := DD) (FD := FD) t b b' ρ E Hv Hcc HE Hf Ho) as (E'' & Ho'' & Hs & _).
      pose proof (Observe_functional _ _ _ _ _ Ho'' Ho') as Heq. injection Heq as ->.
      by apply witseq_of_steps.
    - intros ss Hss. by apply prov_seq.
  Qed.
End classify.
