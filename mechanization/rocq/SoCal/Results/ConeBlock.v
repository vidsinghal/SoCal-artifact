(** * lem:cone-block (a call's descendant set is written whole or not at all)

    TeX: [main-fragments/results/lem-cone-block.tex] (+ [.proof.tex]); the
    trace lemmas cor:call-cone-agreement's proof uses
    ([cor-call-cone-agreement.proof.tex]). Lean: [CallCone.lean]
    ([cone_block], [cone_W], [cone_out], [cone_quiet], [cone_last],
    [cone_main], [lem_cone_block], [lem_cone_block_pat]).

    Fixed throughout ([Section cone]): the T-Let's [Θ_c], the call output
    [L_out^{ρ_out}] with [Θ_c(R'_out) = τ_R] and [typeAt(τ_R, π₀) = τ_o],
    and [A_•] observing [L_out] at [ρ_out]. [𝒞 = InCone Θ_c ρ_out] and
    [𝒞° = InConeProper Θ_c ρ_out] are always read at [Θ_c]; a node is
    "read at [Θ_c]" when its own [Θ] agrees at [R'_out]
    ([judg_theta _ !! R'_out = Some τ_R]), which every node of a
    derivation read at [Θ_c] satisfies ([theta_child]); the node's own
    [OwnWrite] (read at its own [Θ]) and observations are moved to [Θ_c]
    there ([desc_node], [obs_node]). The three cone conditions are
    [Package.ConeInv]; "no [letloc] binds [L_out]" is
    [¬ BindsIn t (loc_atom L_out)].

    Correspondence:
    - item cb:rule: [cone_block_rule] (Lean [cone_block]), also giving
      that no own read lies in [𝒞°];
    - items cb:whole, cb:none, at derivations of expression and clause
      judgments alike (Lean [lem_cone_block], [lem_cone_block_pat]):
      [lem_cone_block], from the per-trace [cone_W] (a trace writing a
      position of [𝒞] writes all of it) and [cone_out] (a trace not
      writing [ρ_out] ends where the three conditions hold);
    - lem:nursery-write-geometry, as the trace argument uses it
      (absent from Rocq so far): [nwg_trace], on each trace (an output
      pending member at a position no input member stands at is written by
      every trace); lem:nursery item 1 ([pending_prov]) gives [pers_out];
    - Lean [cone_quiet], [cone_last], [cone_main]: [cone_quiet],
      [cone_last] (with [last_data]), [cone_main]; [cor_call_cone_agreement]
      itself is in [Results.CallCone].

    Constructive replacements of Lean's classical steps ([W] is not
    decidable here):
    - Lean's case split on "W(D₁) meets 𝒞" (T-Let, in [cone_W] and
      [cone_main]) becomes a decision of [writes ρ_out tr₀] on one trace
      [tr₀] of [D₁] ([writes] is decidable key by key): by [cone_W], a
      trace writes a position of [𝒞] iff it writes [ρ_out];
    - Lean's case split on [OwnWrite] meeting [𝒞] at a prefix rule decides
      [OwnWrite ρ_out] ([own_write_decision]);
    - Lean's [not_forall] at [q ∈ Asym] (T-Case of [cone_main]): the goal
      ([π₀ ≠ []] and an [obs_at] equality) is decidable ([Obs_eq_dec]); a
      silent clause [κ] proves it, so under its negation every clause
      [¬¬]-writes [q], and [nn_forall_list] over the finitely many clauses
      contradicts [Asym]'s second half;
    - Lean's [trace_last_index] (a maximum over indices, [Finset]) and
      [lem_trace_last_write] are replaced by [cone_last]'s premise "the
      output observes [L_out] at [ρ_out] and the trace writes [ρ_out]":
      the last writer of [ρ_out] is located by induction on the trace
      ([writes] decided on the continuation), and its installed value is
      read off [installed_own] / [desc_own]; [⊢wfdecl] is not needed.

    TeX discrepancy (verified, citation only): the proof of item cb:none
    cites lem:silent-clause for "D's output allocation environment equals
    its input one at every position of 𝒞", for an arbitrary derivation
    [D]; lem:silent-clause's statement is about a T-Case node's shared
    input and output. The fact used is the auxiliary claim inside its
    proof (a judgment one of whose traces writes no event at [q] keeps
    [q]): here [Results.Effects.trace_silent] (Lean
    [HasType.obs_unchanged]). Remark (not an error): the survival of
    condition rp:cone-pending "on any trace ... by
    lem:nursery-write-geometry" reads that lemma's rule-level first
    sentence along the trace at hand; [nwg_trace] is that reading, per
    trace. No statement changes. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Results.Syntax Decide Names
  Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Chains Typing Results.Typing Coherent
  Results.Coherent Results.AllocDomain Traces Results.Traces Effects Results.Effects Package Flow Results.Flow
  Results.OutputAtoms Results.Nursery Results.NurseryClear Results.ClaimFlow Results.TraceMap Results.TransportDefs.

(** ** Pending sets of a judgment, and decidable own writes *)

Definition nin (J : Judg) : option LocSet :=
  match J with JExp j => Some (ac_N (ej_in j)) | JPat j => Some (ac_N (pj_in j)) | _ => None end.
Definition nout (J : Judg) : option LocSet :=
  match J with JExp j => Some (ac_N (ej_out j)) | JPat j => Some (ac_N (pj_out j)) | _ => None end.

(** [OwnWrite] decided through the own block's writes ([writes_dec] is
    [Results.Effects]'s). *)
#[local] Instance own_write_decision DD lab q : Decision (OwnWrite DD lab q).
Proof. destruct (decide (writes q (own_block DD lab))) as [H|H]; [left|right]; by rewrite <-writes_own. Defined.

Lemma ExpOrPat_clause J : IsExpOrPat J ↔ ExpClause J.
Proof. by destruct J. Qed.

(** ** Node-level inputs and outputs of the pending set *)

Section ioN.
  Context {DD : Decls} {FD : list FunDecl}.

  Local Ltac bad Hv := apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction.
  Local Ltac names H := exfalso; unfold leaf_rule, prefix_rule in H; simpl in H;
    repeat match type of H with _ ∨ _ => destruct H as [H|H] end; discriminate.

  Lemma ioN_leaf lab ks N N' :
    TValid DD FD (RNode lab ks) → leaf_rule (rule_name (lrule lab)) →
    nin (lconcl lab) = Some N → nout (lconcl lab) = Some N' → ∀ x, x ∈ N' → x ∈ N.
  Proof.
    intros Hv Hn Hin Hout x Hx. destruct lab as [r J].
    destruct J as [[Θ [Γ Σ C] [A0 N0 U] e t [A0' N0' U']]|[Θ s G Ω p t Ω']|j|j]; simpl in Hin, Hout; try discriminate;
      [injection Hin as <-; injection Hout as <-|destruct r; try names Hn; bad Hv].
    destruct r; try names Hn.
    - apply adequacy_Var in Hv as [Hr _]. simpl in Hr. destruct e as [[]| | | | | |]; try done.
      destruct Hr as (_ & _ & _ & (_ & HN & _)). simpl in HN. by rewrite <-HN.
    - apply adequacy_ConcLoc in Hv as [Hr _]. simpl in Hr. destruct e as [[]| | | | | |]; try done.
      destruct Hr as (_ & _ & _ & (_ & HN & _)). simpl in HN. by rewrite <-HN.
    - destruct e as [|f locs args| | | | |]; try bad Hv. apply adequacy_App in Hv as (Hr & _). simpl in Hr.
      destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HN' & _). by apply HN' in Hx as [? _].
    - destruct e as [| |K l args| | | |]; try bad Hv. apply adequacy_Data in Hv as (Hr & _). simpl in Hr.
      destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HN' & _).
      by apply HN' in Hx as [? _].
  Qed.

  Lemma ioN_prefix lab k N N' :
    TValid DD FD (RNode lab [k]) → prefix_rule (rule_name (lrule lab)) →
    nin (lconcl lab) = Some N → nout (lconcl lab) = Some N' →
    ∃ Nk L ρ, nin (tconcl k) = Some Nk ∧ nout (tconcl k) = Some N' ∧ letloc_bind lab = Some (L, ρ) ∧
      ∀ x, x ∈ Nk → x ∈ N ∨ (loc_atom x = L ∧ OwnWrite DD lab (loc_pos x)).
  Proof.
    intros Hv Hn Hin Hout. destruct lab as [r J].
    destruct J as [[Θ [Γ Σ C] [A0 N0 U] e t [A0' N0' U']]|j|j|j]; simpl in Hin, Hout; try discriminate;
      [|destruct r; try names Hn; bad Hv].
    injection Hin as <-; injection Hout as <-. destruct r; try names Hn.
    - destruct e as [| | | |l [R τ| | |] e0| |]; try bad Hv.
      apply adequacy_Start in Hv as (_ & k' & [= <-] & _ & H0).
      apply ExpPrem_inv in H0 as (G1 & A1 & N1 & U1 & O1 & Hc & _ & _ & HN1 & _ & (_ & HO & _)).
      exists N1, (loc_atom l), (loc_pos l). rewrite Hc. simpl in *. split_and!; [done|by rewrite HO|done|].
      intros x Hx. apply HN1 in Hx as [Hx|(π & Hπ & ->)]; [by left|right]. split; [done|].
      eapply (OwnWrite_two_r DD); [reflexivity|]. unfold region_set. apply bool_decide_eq_true. done.
    - destruct e as [| | | |l [|l' K| |] e0| |]; try bad Hv.
      apply adequacy_Tags in Hv as (_ & k' & [= <-] & _ & H0).
      apply ExpPrem_inv in H0 as (G1 & A1 & N1 & U1 & O1 & Hc & _ & _ & HN1 & _ & (_ & HO & _)).
      exists N1, (loc_atom l), (loc_pos l). rewrite Hc. simpl in *. split_and!; [done|by rewrite HO|done|].
      intros x Hx. apply HN1 in Hx as [[Hx|(q & Hq & ->)] _]; [by left|right]. split; [done|].
      eapply (OwnWrite_two_r DD); [reflexivity|]. unfold desc_set. apply bool_decide_eq_true. done.
    - destruct e as [| | | |l [| | |l' K jj t0] e0| |]; try bad Hv.
      apply adequacy_Field in Hv as (_ & k' & [= <-] & _ & H0).
      apply ExpPrem_inv in H0 as (G1 & A1 & N1 & U1 & O1 & Hc & _ & _ & HN1 & _ & (_ & HO & _)).
      exists N1, (loc_atom l), (loc_pos l). rewrite Hc. simpl in *. split_and!; [done|by rewrite HO|done|].
      intros x Hx. rewrite <-HN1 in Hx. apply elem_of_union in Hx as [Hx|Hx]; [by left|right].
      apply elem_of_singleton in Hx as ->. split; [done|].
      eapply (OwnWrite_two_r DD); [reflexivity|]. by apply bool_decide_eq_true.
    - destruct e as [| | | |l [| |t'|] e0| |]; try bad Hv.
      apply adequacy_After in Hv as (_ & k' & [= <-] & _ & H0).
      apply ExpPrem_inv in H0 as (G1 & A1 & N1 & U1 & O1 & Hc & _ & _ & HN1 & _ & (_ & HO & _)).
      exists N1, (loc_atom l), (loc_pos l). rewrite Hc. simpl in *. split_and!; [done|by rewrite HO|done|].
      intros x Hx. apply HN1 in Hx as [Hx|(q & Hq & ->)]; [by left|right]. split; [done|].
      eapply (OwnWrite_two_r DD); [reflexivity|]. unfold desc_set. apply bool_decide_eq_true. done.
  Qed.

  Lemma ioN_pattern lab k N N' :
    TValid DD FD (RNode lab [k]) → rule_name (lrule lab) = NPatternR →
    nin (lconcl lab) = Some N → nout (lconcl lab) = Some N' → nin (tconcl k) = Some N ∧ nout (tconcl k) = Some N'.
  Proof.
    intros Hv Hn Hin Hout. destruct lab as [r J]. destruct r; try discriminate.
    destruct J as [j|[Θ s [Γ Σ C] [A0 N0 U] [K bs e] t [A0' N0' U']]|j|j]; simpl in Hin, Hout; try discriminate;
      try bad Hv. injection Hin as <-; injection Hout as <-.
    apply adequacy_Pattern in Hv as (_ & k' & [= <-] & _ & H0).
    apply ExpPrem_inv in H0 as (G1 & A1 & N1 & U1 & O1 & Hc & _ & _ & HN1 & _ & (_ & HO & _)).
    rewrite Hc. simpl in *. by rewrite HN1, HO.
  Qed.

  Lemma ioN_letregion lab k R N N' :
    TValid DD FD (RNode lab [k]) → rule_name (lrule lab) = NLetRegionR → letregion_of lab = Some R →
    nin (lconcl lab) = Some N → nout (lconcl lab) = Some N' →
    nin (tconcl k) = Some N ∧ nout (tconcl k) = Some N' ∧ ∀ x, x ∈ N' → pos_region (loc_pos x) ≠ R.
  Proof.
    intros Hv Hn HR Hin Hout. destruct lab as [r J]. destruct r as [| | | | | | | | | | |A2 U2| |]; try discriminate.
    destruct J as [[Θ G [A0 N0 U] e t [A0' N0' U']]|j|j|j]; simpl in Hin, Hout; try discriminate; try bad Hv.
    injection Hin as <-; injection Hout as <-. unfold letregion_of in HR. simpl in HR.
    destruct e as [| | | | |R' τa e0|]; try discriminate. injection HR as ->.
    apply adequacy_LetRegion in Hv as (Hr & k' & [= <-] & _ & H0). simpl in Hr.
    destruct Hr as (_ & _ & _ & HNR & _).
    apply ExpPrem_inv in H0 as (G1 & A1 & N1 & U1 & O1 & Hc & _ & _ & HN1 & _ & (_ & HO & _)).
    rewrite Hc. simpl in *. by rewrite HN1, HO.
  Qed.

  Lemma ioN_let lab k0 k1 N N' :
    TValid DD FD (RNode lab [k0; k1]) → rule_name (lrule lab) = NLetR →
    nin (lconcl lab) = Some N → nout (lconcl lab) = Some N' →
    ∃ M, nin (tconcl k0) = Some N ∧ nout (tconcl k0) = Some M ∧ nin (tconcl k1) = Some M ∧ nout (tconcl k1) = Some N'.
  Proof.
    intros Hv Hn Hin Hout. destruct lab as [r J]. destruct r as [| | | |mid| | | | | | | | |]; try discriminate.
    destruct J as [[Θ [Γ Σ C] [A0 N0 U] e t [A0' N0' U']]|j|j|j]; simpl in Hin, Hout; try discriminate; try bad Hv.
    injection Hin as <-; injection Hout as <-.
    destruct e as [| | |x t1 e1 e2| | |]; try bad Hv.
    apply adequacy_Let in Hv as (k0' & k1' & [= <- <-] & _ & _ & H0 & H1).
    apply ExpPrem_inv in H0 as (G0 & A1 & N1 & U1 & O1 & Hc0 & _ & _ & HN1 & _ & (_ & HO1 & _)).
    apply ExpPrem_inv in H1 as (G2 & A2 & N2 & U2 & O2 & Hc1 & _ & _ & HN2 & _ & (_ & HO2 & _)).
    exists (ac_N mid). rewrite Hc0, Hc1. simpl in *. split_and!; [by rewrite HN1|by rewrite HO1|by rewrite HN2|by rewrite HO2].
  Qed.

  Lemma ioN_case lab ks i k N N' :
    TValid DD FD (RNode lab ks) → rule_name (lrule lab) = NCaseR → 1 ≤ i → ks !! i = Some k →
    nin (lconcl lab) = Some N → nout (lconcl lab) = Some N' → nin (tconcl k) = Some N ∧ nout (tconcl k) = Some N'.
  Proof.
    intros Hv Hn Hi Hk Hin Hout. destruct lab as [r J]. destruct r as [| | | | | |sc| | | | | | |]; try discriminate.
    destruct J as [[Θ G [A0 N0 U] e t [A0' N0' U']]|j|j|j]; simpl in Hin, Hout; try discriminate; try bad Hv.
    injection Hin as <-; injection Hout as <-.
    destruct e as [| | | | | |v pats]; try bad Hv.
    apply adequacy_Case in Hv as (_ & Hlen & _ & Hl).
    destruct i as [|i]; [lia|].
    destruct (lookup_lt_is_Some_2 pats i) as [p Hp]; [apply lookup_lt_Some in Hk; lia|].
    destruct (Hl i p k Hp Hk) as [_ Hc].
    apply PatPrem_inv in Hc as (Gc & Ac & Nc & Uc & Oc & Hcc & _ & _ & HN & _ & (_ & HO & _)).
    rewrite Hcc. simpl in *. by rewrite HN, HO.
  Qed.

  (** The children of the one- and two-premise rules. *)
  Lemma kids_one lab ks : TValid DD FD (RNode lab ks) →
    prefix_rule (rule_name (lrule lab)) ∨ rule_name (lrule lab) = NPatternR ∨ rule_name (lrule lab) = NLetRegionR →
    ∃ k, ks = [k].
  Proof.
    intros Hv Hn. shapes Hv; simpl in Hn; try (exfalso; unfold prefix_rule in Hn;
      repeat match type of Hn with _ ∨ _ => destruct Hn as [Hn|Hn] end; discriminate).
    - destruct Ω0. apply adequacy_Pattern in Hv as (_ & k & -> & _). by exists k.
    - apply adequacy_Start in Hv as (_ & k & -> & _). by exists k.
    - apply adequacy_Tags in Hv as (_ & k & -> & _). by exists k.
    - apply adequacy_Field in Hv as (_ & k & -> & _). by exists k.
    - apply adequacy_After in Hv as (_ & k & -> & _). by exists k.
    - apply adequacy_LetRegion in Hv as (_ & k & -> & _). by exists k.
  Qed.

  Lemma kids_let lab ks : TValid DD FD (RNode lab ks) → rule_name (lrule lab) = NLetR → ∃ k0 k1, ks = [k0; k1].
  Proof.
    intros Hv Hn. shapes Hv; simpl in Hn; try discriminate.
    apply adequacy_Let in Hv as (k0 & k1 & -> & _). by exists k0, k1.
  Qed.

  Lemma letregion_some lab ks : TValid DD FD (RNode lab ks) → rule_name (lrule lab) = NLetRegionR →
    ∃ R, letregion_of lab = Some R.
  Proof. intros Hv Hn. shapes Hv; simpl in Hn; try discriminate. by exists R. Qed.

  (** A prefix rule writes at its bound atom. *)
  Lemma writer_atom_bind lab L : prefix_rule (rule_name (lrule lab)) → writer_atom lab = Some L →
    ∃ ρ, letloc_bind lab = Some (L, ρ).
  Proof.
    intros Hp. destruct lab as [r [j| | |]]; unfold writer_atom, letloc_bind; simpl;
      destruct r; simpl in Hp; try (exfalso; unfold prefix_rule in Hp;
      repeat match type of Hp with _ ∨ _ => destruct Hp as [Hp|Hp] end; discriminate); try done;
      destruct (ej_e j); try done; intros [= <-]; by eexists.
  Qed.

  Lemma nout_of_nin J N : nin J = Some N → ∃ N', nout J = Some N'.
  Proof. destruct J; simpl; try discriminate; intros _; by eexists. Qed.

  Lemma child_ep lab ks i k : TValid DD FD (RNode lab ks) → IsExpOrPat (lconcl lab) → ks !! i = Some k →
    IsExpOrPat (tconcl k).
  Proof. intros Hv He Hk. apply ExpOrPat_clause. apply ExpOrPat_clause in He. by eapply TValid_child_expclause. Qed.

  (** lem:nursery-write-geometry, on each trace: a member of the output
      pending set at a position no input member stands at is written by
      every trace. *)
  Theorem nwg_trace t tr : TValid DD FD t → IsTrace DD t tr →
    ∀ Ni No x, nin (tconcl t) = Some Ni → nout (tconcl t) = Some No → x ∈ No →
    (∀ l', l' ∈ Ni → loc_pos l' ≠ loc_pos x) → writes (loc_pos x) tr.
  Proof.
    intros Hv Ht. revert Hv. induction Ht as [lab ks Hl|lab k tr Hp _ IH|lab k tr Hp _ IH|lab k tr R Hp HR _ IH
      |lab k0 k1 tr0 tr1 Hp _ IH0 _ IH1|lab ks i k tr Hp Hi Hk _ IH]; intros Hv Ni No x Hin Hout Hx Hno;
      rewrite !tconcl_node in Hin, Hout.
    - exfalso. apply (Hno x); [by eapply ioN_leaf|done].
    - destruct (ioN_prefix lab k Ni No Hv Hp Hin Hout) as (Nk & L & ρ & Hik & Hok & _ & Hadd).
      apply writes_app. destruct (decide (OwnWrite DD lab (loc_pos x))) as [Hw|Hw]; [left; by apply writes_own|right].
      apply (IH (TValid_child _ _ 0 k Hv eq_refl) Nk No x Hik Hok Hx). intros l' Hl' Heq.
      destruct (Hadd l' Hl') as [Hl''|[_ Hw']]; [by apply (Hno l')|]. apply Hw. by rewrite <-Heq.
    - destruct (ioN_pattern lab k Ni No Hv Hp Hin Hout) as [Hik Hok].
      exact (IH (TValid_child _ _ 0 k Hv eq_refl) Ni No x Hik Hok Hx Hno).
    - destruct (ioN_letregion lab k R Ni No Hv Hp HR Hin Hout) as (Hik & Hok & HNR).
      apply writes_erase; [by apply HNR|]. exact (IH (TValid_child _ _ 0 k Hv eq_refl) Ni No x Hik Hok Hx Hno).
    - destruct (ioN_let lab k0 k1 Ni No Hv Hp Hin Hout) as (M & H0i & H0o & H1i & H1o).
      apply writes_app. destruct (decide (writes (loc_pos x) tr0)) as [|Hn0]; [by left|right].
      apply (IH1 (TValid_child _ _ 1 k1 Hv eq_refl) M No x H1i H1o Hx). intros l' Hl' Heq. apply Hn0. rewrite <-Heq.
      apply (IH0 (TValid_child _ _ 0 k0 Hv eq_refl) Ni M l' H0i H0o Hl'). intros l'' Hl'' Heq'.
      apply (Hno l'' Hl''). congruence.
    - destruct (ioN_case lab ks i k Ni No Hv Hp Hi Hk Hin Hout) as [Hik Hok].
      exact (IH (TValid_child _ _ i k Hv Hk) Ni No x Hik Hok Hx Hno).
  Qed.

  (** A location absent from the input pending set, on an atom no [letloc]
      binds, is absent from the output one (lem:nursery item 1). *)
  Lemma pers_out t Ni No x : TValid DD FD t → ClauseComplete t → IsExpOrPat (tconcl t) →
    nin (tconcl t) = Some Ni → nout (tconcl t) = Some No → x ∈ No → x ∉ Ni → ¬ BindsIn t (loc_atom x) → False.
  Proof.
    intros Hv Hcc He Hin Hout Hx Hn Hb.
    assert (Hpp : PendProv (DD := DD) t Ni).
    { apply (pending_prov t Hv Hcc He). intros Θ G Ω τ Ω' Hs.
      destruct (tconcl t) as [j|j| |]; simpl in Hs, Hin; try discriminate; injection Hs as _ _ <- _ _;
        injection Hin as ->; done. }
    assert (Hs : ∃ Θ G Ω τ Ω', JStat (tconcl t) = Some (Θ, G, Ω, τ, Ω') ∧ ac_N Ω' = No).
    { destruct (tconcl t) as [j|j| |]; simpl in Hout; try discriminate; injection Hout as <-;
        by eexists _, _, _, _, _. }
    destruct Hs as (Θ & G & Ω & τ & Ω' & Hs & <-).
    destruct (pp_root t Ni Θ G Ω τ Ω' x Hpp Hs Hx) as [Hx'|(p & lab & ρ & _ & _ & _ & _ & _ & Hl & Hlb & _)];
      [done|]. apply Hb. by exists p, lab, ρ.
  Qed.

  Lemma jin_of_nin J N : nin J = Some N → ∃ A, jin J = Some A.
  Proof. destruct J; simpl; try discriminate; intros _; by eexists. Qed.

  (** The rules of an expression or clause judgment, by trace row. *)
  Lemma rule_class lab ks : TValid DD FD (RNode lab ks) → IsExpOrPat (lconcl lab) →
    leaf_rule (rule_name (lrule lab)) ∨ prefix_rule (rule_name (lrule lab)) ∨
    rule_name (lrule lab) = NPatternR ∨ rule_name (lrule lab) = NLetRegionR ∨
    rule_name (lrule lab) = NLetR ∨ rule_name (lrule lab) = NCaseR.
  Proof. intros Hv He. shapes Hv; simpl in He |- *; try done; unfold leaf_rule, prefix_rule; tauto. Qed.

  (** [MustAgree], one rule row at a time. *)
  Lemma MA_leaf lab ks q : leaf_rule (rule_name (lrule lab)) → MustAgree DD (RNode lab ks) q → OwnRead DD lab q.
  Proof. intros Hl HM. simpl in HM. destruct Hl as [H|[H|[H|H]]]; rewrite H in HM; done. Qed.

  Lemma MA_prefix lab k q : prefix_rule (rule_name (lrule lab)) → MustAgree DD (RNode lab [k]) q →
    OwnRead DD lab q ∨ (MustAgree DD k q ∧ ¬ OwnWrite DD lab q).
  Proof.
    intros Hp HM. simpl in HM.
    destruct Hp as [H|[H|[H|H]]]; rewrite H in HM; (destruct HM as [|[(M & HMk & HMq) Hw]]; [by left|right]);
      simpl in HMk; injection HMk as <-; done.
  Qed.

  Lemma MA_pattern lab k q : rule_name (lrule lab) = NPatternR → MustAgree DD (RNode lab [k]) q → MustAgree DD k q.
  Proof. intros H HM. simpl in HM. rewrite H in HM. destruct HM as (M & HMk & HMq). simpl in HMk. by injection HMk as <-. Qed.

  Lemma MA_letregion lab k q : rule_name (lrule lab) = NLetRegionR → MustAgree DD (RNode lab [k]) q → MustAgree DD k q.
  Proof.
    intros H HM. simpl in HM. rewrite H in HM. destruct HM as [(M & HMk & HMq) _]. simpl in HMk. by injection HMk as <-.
  Qed.

  Lemma MA_let lab k0 k1 q : rule_name (lrule lab) = NLetR → MustAgree DD (RNode lab [k0; k1]) q →
    MustAgree DD k0 q ∨ (MustAgree DD k1 q ∧ ¬ W DD k0 q).
  Proof.
    intros H HM. simpl in HM. rewrite H in HM. destruct HM as [(M & HMk & HMq)|[(M & HMk & HMq) (k0' & Hk0 & HW)]].
    - left. simpl in HMk. by injection HMk as <-.
    - right. simpl in HMk, Hk0. injection HMk as <-. injection Hk0 as <-. done.
  Qed.

  Lemma MA_case lab ks q : rule_name (lrule lab) = NCaseR → MustAgree DD (RNode lab ks) q →
    (∃ i k, 1 ≤ i ∧ ks !! i = Some k ∧ MustAgree DD k q) ∨ Asym DD ks q.
  Proof.
    intros H HM. simpl in HM. rewrite H in HM. destruct HM as [(i & M & Hi & HMk & HMq)|HA]; [left|by right].
    rewrite list_lookup_map_std in HMk. destruct (ks !! i) as [k|] eqn:Hk; simpl in HMk; [|done].
    injection HMk as <-. by exists i, k.
  Qed.
End ioN.

(** ** The call cone at a fixed [Θ₀] *)

Section cone.
  Context {DD : Decls} {FD : list FunDecl}.
  Context (Θc : Theta) (lout : Loc) (Ab : AEnv) (τR τo : Ty).
  Context (HR : Θc !! pos_region (loc_pos lout) = Some τR).
  Context (Hτ : TypeAt DD τR (pos_path (loc_pos lout)) τo).
  Context (HAb : obs_at DD Θc Ab (loc_pos lout) = Some (OLoc lout)).

  Local Notation ρo := (loc_pos lout).
  Local Notation Rout := (pos_region (loc_pos lout)).

  (** *** Positions *)

  Lemma cone_inv q : InCone DD Θc ρo q →
    pos_region q = Rout ∧ ∃ πc, PathOf DD τo πc ∧ pos_path q = pos_path ρo ++ πc.
  Proof.
    intros [Hr (τ1 & H1 & τ & πc & Ht & Hp & Hq)]. rewrite HR in H1. injection H1 as <-.
    rewrite (TypeAt_functional _ _ _ _ Ht Hτ) in Hp. split; [done|]. by exists πc.
  Qed.

  Lemma cone_self : InCone DD Θc ρo ρo.
  Proof. split; [done|]. exists τR. split; [done|]. exists τo, []. split_and!; [done|constructor|by rewrite app_nil_r]. Qed.

  Lemma coneP_ne q : InConeProper DD Θc ρo q → ∃ πc, πc ≠ [] ∧ pos_region q = Rout ∧ pos_path q = pos_path ρo ++ πc.
  Proof.
    intros [Hc Hne]. destruct (cone_inv q Hc) as [Hr (πc & _ & Hq)]. exists πc. split_and!; [|done|done].
    intros ->. apply Hne. rewrite app_nil_r in Hq. destruct q as [qr qp]. simpl in *. subst. apply Pos_eta.
  Qed.

  Lemma coneP_path q : InConeProper DD Θc ρo q → pos_path q ≠ [].
  Proof. intros (πc & Hne & _ & Hq)%coneP_ne Hn. rewrite Hn in Hq. symmetry in Hq. by apply app_eq_nil in Hq as [_ ?]. Qed.

  Lemma cone_path q : pos_path ρo ≠ [] → InCone DD Θc ρo q → pos_path q ≠ [].
  Proof. intros Hne (_ & πc & _ & Hq)%cone_inv Hn. rewrite Hn in Hq. symmetry in Hq. by apply app_eq_nil in Hq as [? _]. Qed.

  Lemma obs_node Θn A q : Θn !! Rout = Some τR → pos_region q = Rout → obs_at DD Θn A q = obs_at DD Θc A q.
  Proof. intros Hn Hq. apply obs_theta_agree. rewrite Hq, Hn. by rewrite HR. Qed.

  Lemma desc_node Θn ρ q : Θn !! Rout = Some τR → pos_region ρ = Rout → desc_set DD Θn ρ q = desc_set DD Θc ρ q.
  Proof. intros Hn Hρ. unfold desc_set, DescAt. apply bool_decide_ext. rewrite Hρ, Hn, HR. done. Qed.

  (** Two descendant sets meeting: the writer's root stands in [𝒞], or its
      set contains [𝒞]. *)
  Lemma desc_meet ρ q : desc_set DD Θc ρ q = true → InCone DD Θc ρo q →
    InCone DD Θc ρo ρ ∨ ∀ q', InCone DD Θc ρo q' → desc_set DD Θc ρ q' = true.
  Proof.
    intros Hd Hc. apply bool_decide_eq_true in Hd as [Hrq (τ1 & H1 & τ & πc & Ht & Hp & Hq)].
    destruct (cone_inv q Hc) as [Hrq' (πc' & Hp' & Hq')].
    assert (Hρr : pos_region ρ = Rout) by congruence. rewrite Hρr, HR in H1. injection H1 as <-.
    rewrite Hq in Hq'. apply app_eq_app in Hq' as (m & [[Hπ Hm]|[Hπ Hm]]).
    - left. split; [done|]. exists τR. split; [done|]. exists τo, m. split_and!; [done| |done].
      rewrite Hm in Hp'. apply PathOf_app_inv in Hp' as (τ0 & Ht0 & _). by eapply TypeAt_PathOf.
    - right. intros q' Hc'. destruct (cone_inv q' Hc') as [Hr2 (δ & Hpδ & Hq2)]. apply bool_decide_eq_true.
      split; [congruence|]. exists τR. split; [by rewrite Hρr|]. exists τ, (m ++ δ). split_and!; [done| |].
      + pose proof Hτ as Hτ'. rewrite Hπ in Hτ'. apply TypeAt_app_inv in Hτ' as (τ0 & Ht0 & Ht0').
        rewrite (TypeAt_functional _ _ _ _ Ht0 Ht) in Ht0'. by apply (PathOf_app _ _ τo).
      + by rewrite Hq2, Hπ, app_assoc.
  Qed.

  (** A descendant set holding [ρ_out] holds all of [𝒞]; its root is a
      strict prefix of [ρ_out] unless it is [ρ_out]. *)
  Lemma desc_sup ρ : desc_set DD Θc ρ ρo = true → ∀ q', InCone DD Θc ρo q' → desc_set DD Θc ρ q' = true.
  Proof.
    intros Hd. destruct (desc_meet ρ ρo Hd cone_self) as [Hc|H]; [|done].
    apply bool_decide_eq_true in Hd as [Hr (τ1 & H1 & τ & πc & Ht & Hp & Hq)].
    destruct (cone_inv ρ Hc) as [Hr' (m & _ & Hm)].
    assert (Hl : πc ++ m = []).
    { rewrite Hq, <-app_assoc in Hm. apply (f_equal length) in Hm. rewrite !length_app in Hm.
      apply nil_length_inv. rewrite length_app. lia. }
    apply app_eq_nil in Hl as [-> ->]. rewrite app_nil_r in Hq.
    assert (ρ = ρo) as -> by (destruct ρ as [r p]; simpl in *; subst; apply Pos_eta). intros q' Hq'.
    apply bool_decide_eq_true. by destruct Hq'.
  Qed.

  (** *** The cone conditions, by observations *)

  Lemma cinv_obs A N q : ConeInv DD Θc lout Ab A N → InCone DD Θc ρo q → obs_at DD Θc A q = obs_at DD Θc Ab q.
  Proof. intros (_ & _ & H3) Hq. apply obs_eq_of_iff, H3, Hq. Qed.

  Lemma cinv_mk A N : (∀ l, l ∈ N → ¬ InConeProper DD Θc ρo (loc_pos l)) → lout ∉ N →
    (∀ q, InCone DD Θc ρo q → obs_at DD Θc A q = obs_at DD Θc Ab q) → ConeInv DD Θc lout Ab A N.
  Proof. intros H1 H2 H3. split_and!; [done|done|]. intros q Hq o. rewrite <-!obs_at_spec, H3; done. Qed.

  Lemma cinv_at_out Θn A N : Θn !! Rout = Some τR → ConeInv DD Θc lout Ab A N → obs_at DD Θn A ρo = Some (OLoc lout).
  Proof. intros Hn Hc. rewrite (obs_node Θn A ρo Hn eq_refl), (cinv_obs A N ρo Hc cone_self). done. Qed.

  Lemma cinv_proper A A' N : AEnvEq A A' → ConeInv DD Θc lout Ab A N → ConeInv DD Θc lout Ab A' N.
  Proof.
    intros HA Hc. pose proof Hc as (H1 & H2 & _). apply cinv_mk; [done|done|]. intros q Hq.
    rewrite <-(obs_proper _ _ _ q HA). by apply (cinv_obs A N).
  Qed.

  (** *** Item cb:rule: one rule's own block *)

  Local Ltac noown := split; [intros q (w & Hw & _); simpl in Hw; by apply not_elem_of_nil in Hw
    |intros q Hq; unfold OwnRead in Hq; simpl in Hq; by apply not_elem_of_nil in Hq].

  Local Ltac own2 H := let w := fresh "w" in let Hw := fresh "Hw" in
    unfold OwnWrite in H; simpl in H; destruct H as (w & Hw & H); apply elem_of_cons in Hw as [Hw|Hw];
    [discriminate|]; apply elem_of_list_singleton in Hw; injection Hw as ->.
  Local Ltac own2g := unfold OwnWrite; simpl; eexists; split; [right; left|].

  Local Ltac read_at Hq := unfold OwnRead in Hq; simpl in Hq;
    apply elem_of_cons in Hq as [[= ->]|Hq]; [|by apply elem_of_list_singleton in Hq].

  (** At a node whose input satisfies the three cone conditions, an own
      write meeting [𝒞] covers [𝒞], and no own read is in [𝒞°]. *)
  Theorem cone_block_rule lab ks Ai Ni :
    TValid DD FD (RNode lab ks) → judg_theta (lconcl lab) !! Rout = Some τR →
    jin (lconcl lab) = Some Ai → nin (lconcl lab) = Some Ni → ConeInv DD Θc lout Ab Ai Ni →
    (∀ q, OwnWrite DD lab q → InCone DD Θc ρo q → ∀ q', InCone DD Θc ρo q' → OwnWrite DD lab q') ∧
    (∀ q, OwnRead DD lab q → ¬ InConeProper DD Θc ρo q).
  Proof.
    intros Hv HΘ Hin HNin Hc. pose proof Hc as (H1 & H2 & _).
    pose proof (cinv_at_out _ Ai Ni HΘ Hc) as HAo.
    assert (Hdesc : ∀ ρ, ¬ InConeProper DD Θc ρo ρ → ∀ q, desc_set DD (judg_theta (lconcl lab)) ρ q = true →
      InCone DD Θc ρo q → ∀ q', InCone DD Θc ρo q' → desc_set DD (judg_theta (lconcl lab)) ρ q' = true).
    { intros ρ Hρ q Hd Hq q' Hq'.
      assert (Hρr : pos_region ρ = Rout).
      { apply bool_decide_eq_true in Hd as [Hr _]. destruct Hq as [Hq _]. congruence. }
      rewrite (desc_node _ ρ q HΘ Hρr) in Hd. rewrite (desc_node _ ρ q' HΘ Hρr).
      destruct (desc_meet ρ q Hd Hq) as [Hcρ|Hall]; [|by apply Hall].
      destruct (decide (ρ = ρo)) as [->|Hne]; [|by destruct Hρ]. by apply bool_decide_eq_true. }
    shapes Hv; simpl in HΘ, Hin, HNin, Hdesc, HAo; try noown.
    - destruct G0 as [Γ0 Σ0 C0], Ω0 as [A0 N0 U0], Ω1 as [A1 N1 U1]. injection HNin as <-. split.
      + intros q (w & Hw & _). simpl in Hw. apply elem_of_list_singleton in Hw. discriminate.
      + intros q Hq. unfold OwnRead in Hq. simpl in Hq. apply elem_of_list_singleton in Hq as [= ->].
        apply adequacy_App in Hv as (Hr & _). simpl in Hr.
        destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & HN & _). by apply H1.
    - destruct G0 as [Γ0 Σ0 C0], Ω0 as [A0 N0 U0], Ω1 as [A1 N1 U1]. injection HNin as <-.
      apply adequacy_Data in Hv as (Hr & _). simpl in Hr.
      destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & HlN & _). split.
      + intros q Hq Hqc q' Hq'. own2 Hq. own2g.
        by apply (Hdesc (loc_pos l) (H1 l HlN) q).
      + intros q Hq. read_at Hq. by apply H1.
    - injection Hin as <-. injection HNin as <-. apply adequacy_Start in Hv as (Hr & _). simpl in Hr.
      destruct Hr as (_ & Hphi & _). split.
      + intros q Hq Hqc. exfalso. own2 Hq.
        apply bool_decide_eq_true in Hq as [HqR _]. destruct Hqc as [Hqr _].
        apply Observe_phi_iff in Hphi as [Hu _]. apply obs_at_spec in HAo. unfold ObsAt in HAo.
        apply Observe_loc_iff in HAo as (τ1 & f & L & _ & _ & Hs & _). simpl in Hu. congruence.
      + intros q Hq HqP. read_at Hq. by apply (coneP_path _ HqP).
    - injection Hin as <-. injection HNin as <-. apply adequacy_Tags in Hv as (Hr & _). simpl in Hr.
      destruct Hr as (Hl' & _ & Hl'N & _). split.
      + intros q Hq Hqc q' Hq'. own2 Hq. own2g.
        assert (Hρ : ¬ InConeProper DD Θc ρo (loc_pos l)) by (rewrite <-Hl'; by apply H1).
        by apply (Hdesc (loc_pos l) Hρ q).
      + intros q Hq. read_at Hq. rewrite <-Hl'. by apply H1.
    - injection Hin as <-. injection HNin as <-. apply adequacy_Field in Hv as (Hr & _). simpl in Hr.
      destruct Hr as (Hl' & _ & Hobs & Hl'N & _). split.
      + intros q Hq Hqc. exfalso. own2 Hq. apply bool_decide_eq_true in Hq as ->.
        assert (Hp : loc_pos l' = ρo).
        { destruct (decide (loc_pos l' = ρo)) as [|Hne]; [done|]. exfalso. apply (H1 l' Hl'N). split; [|done].
          by rewrite Hl'. }
        rewrite <-Hl', Hp in Hobs. apply obs_at_spec in Hobs. rewrite HAo in Hobs. injection Hobs as <-. done.
      + intros q Hq. read_at Hq. rewrite <-Hl'. by apply H1.
    - injection Hin as <-. injection HNin as <-. apply adequacy_After in Hv as (Hr & _). simpl in Hr.
      destruct Hr as (_ & _ & _ & _ & _ & _ & Hnr & _).
      assert (Hρ : ¬ InConeProper DD Θc ρo (loc_pos l)).
      { intros HP. destruct (Hnr (coneP_path _ HP)) as [Lx HLx]. by apply (H1 _ HLx). }
      split.
      + intros q Hq Hqc q' Hq'. own2 Hq. own2g.
        by apply (Hdesc (loc_pos l) Hρ q).
      + intros q Hq. read_at Hq. done.
  Qed.

  (** With [π₀ ≠ []] and no input pending member in [𝒞], a rule that does
      not write [ρ_out] writes nothing in [𝒞] (Lean [cone_quiet_own]). *)
  Theorem quiet_own lab ks Ni :
    TValid DD FD (RNode lab ks) → judg_theta (lconcl lab) !! Rout = Some τR → nin (lconcl lab) = Some Ni →
    pos_path ρo ≠ [] → (∀ l, l ∈ Ni → ¬ InCone DD Θc ρo (loc_pos l)) → ¬ OwnWrite DD lab ρo →
    ∀ q, OwnWrite DD lab q → ¬ InCone DD Θc ρo q.
  Proof.
    intros Hv HΘ HNin Hπ Hcl Hno.
    assert (Hdesc : ∀ ρ, ¬ InCone DD Θc ρo ρ → ∀ q, desc_set DD (judg_theta (lconcl lab)) ρ q = true →
      InCone DD Θc ρo q → desc_set DD (judg_theta (lconcl lab)) ρ ρo = true).
    { intros ρ Hρ q Hd Hq.
      assert (Hρr : pos_region ρ = Rout).
      { apply bool_decide_eq_true in Hd as [Hr _]. destruct Hq as [Hq _]. congruence. }
      rewrite (desc_node _ ρ q HΘ Hρr) in Hd. rewrite (desc_node _ ρ ρo HΘ Hρr).
      destruct (desc_meet ρ q Hd Hq) as [Hcρ|Hall]; [done|]. apply Hall, cone_self. }
    shapes Hv; simpl in HΘ, HNin, Hdesc;
      try (intros q (w & Hw & _); simpl in Hw; by apply not_elem_of_nil in Hw).
    - intros q (w & Hw & _). simpl in Hw. apply elem_of_list_singleton in Hw. discriminate.
    - destruct G0 as [Γ0 Σ0 C0], Ω0 as [A0 N0 U0], Ω1 as [A1 N1 U1]. injection HNin as <-.
      apply adequacy_Data in Hv as (Hr & _). simpl in Hr.
      destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & HlN & _).
      intros q Hq Hqc. own2 Hq. apply Hno.
      own2g. by apply (Hdesc (loc_pos l) (Hcl l HlN) q).
    - injection HNin as <-. apply adequacy_Start in Hv as (Hr & _). simpl in Hr. destruct Hr as (_ & _ & HΘR & _).
      intros q Hq Hqc. own2 Hq. apply bool_decide_eq_true in Hq as [HqR _].
      destruct Hqc as [Hqr _]. apply Hno. own2g. apply bool_decide_eq_true.
      split; [congruence|]. exists τR. split; [simpl; congruence|]. by eapply TypeAt_PathOf.
    - injection HNin as <-. apply adequacy_Tags in Hv as (Hr & _). simpl in Hr. destruct Hr as (Hl' & _ & Hl'N & _).
      intros q Hq Hqc. own2 Hq. apply Hno.
      own2g. assert (Hρ : ¬ InCone DD Θc ρo (loc_pos l)) by (rewrite <-Hl'; by apply Hcl).
      by apply (Hdesc (loc_pos l) Hρ q).
    - injection HNin as <-. apply adequacy_Field in Hv as (Hr & _). simpl in Hr. destruct Hr as (Hl' & _ & _ & Hl'N & _).
      intros q Hq Hqc. own2 Hq. apply bool_decide_eq_true in Hq as ->.
      apply (Hcl l' Hl'N). by rewrite Hl'.
    - injection HNin as <-. apply adequacy_After in Hv as (Hr & _). simpl in Hr.
      destruct Hr as (_ & _ & _ & _ & _ & _ & Hnr & _).
      assert (Hρ : ¬ InCone DD Θc ρo (loc_pos l)).
      { intros Hc. destruct (Hnr (cone_path _ Hπ Hc)) as [Lx HLx]. by apply (Hcl _ HLx). }
      intros q Hq Hqc. own2 Hq. apply Hno.
      own2g. by apply (Hdesc (loc_pos l) Hρ q).
  Qed.

  (** *** The cone conditions pass to a continuation *)

  Lemma cone_pass_prefix lab k Ai Ni :
    TValid DD FD (RNode lab [k]) → prefix_rule (rule_name (lrule lab)) →
    judg_theta (lconcl lab) !! Rout = Some τR → ¬ BindsIn (RNode lab [k]) (loc_atom lout) →
    jin (lconcl lab) = Some Ai → nin (lconcl lab) = Some Ni → ConeInv DD Θc lout Ab Ai Ni →
    (∀ q, InCone DD Θc ρo q → ¬ OwnWrite DD lab q) →
    ∃ Ak Nk, jin (tconcl k) = Some Ak ∧ nin (tconcl k) = Some Nk ∧ judg_theta (tconcl k) !! Rout = Some τR ∧
      ConeInv DD Θc lout Ab Ak Nk.
  Proof.
    intros Hv Hp HΘ Hb Hin HNin Hc Hmiss. pose proof Hc as (H1 & H2 & _).
    destruct (jout_of_jin _ _ Hin) as [Ao Hout]. destruct (nout_of_nin _ _ HNin) as [No HNout].
    destruct (io_prefix lab k Ai Ao Hv Hp Hin Hout) as (_ & Hth & Ac & Ak & Hi & HA & _ & _).
    destruct (ioN_prefix lab k Ni No Hv Hp HNin HNout) as (Nk & L & ρ & Hik & _ & Hlb & Hadd).
    destruct (local_update DD lab) as [A0|] eqn:HL; [|done]. simpl in HA.
    exists Ac, Nk. rewrite Hth. split_and!; [done|done|done|]. apply cinv_mk.
    - intros x Hx HxP. destruct (Hadd x Hx) as [Hx'|[_ Hw]]; [by apply (H1 x)|]. by apply (Hmiss _ (proj1 HxP)).
    - intros Hx. destruct (Hadd lout Hx) as [Hx'|[Ha _]]; [done|]. apply Hb. rewrite Ha. by apply (BindsIn_root _ _ _ ρ).
    - intros q Hq. rewrite <-(cinv_obs Ai Ni q Hc Hq). destruct (cone_inv q Hq) as [Hr _].
      rewrite <-(obs_proper _ _ _ q HA). rewrite <-!(obs_node (judg_theta (lconcl lab)) _ q HΘ Hr).
      apply (local_update_off lab Ai A0 q Hin HL). by apply Hmiss.
  Qed.

  Lemma cone_pass_letregion lab k R Ai Ni :
    TValid DD FD (RNode lab [k]) → rule_name (lrule lab) = NLetRegionR → letregion_of lab = Some R →
    judg_theta (lconcl lab) !! Rout = Some τR →
    jin (lconcl lab) = Some Ai → nin (lconcl lab) = Some Ni → ConeInv DD Θc lout Ab Ai Ni →
    ∃ Ak, jin (tconcl k) = Some Ak ∧ nin (tconcl k) = Some Ni ∧ judg_theta (tconcl k) !! Rout = Some τR ∧
      R ≠ Rout ∧ ConeInv DD Θc lout Ab Ak Ni.
  Proof.
    intros Hv Hp HR' HΘ Hin HNin Hc. pose proof Hc as (H1 & H2 & _).
    destruct (jout_of_jin _ _ Hin) as [Ao Hout]. destruct (nout_of_nin _ _ HNin) as [No HNout].
    destruct (io_letregion lab k R Ai Ao Hv Hp HR' Hin Hout) as (_ & HΘR & Hth & Ac & Ak & Hi & HA & _ & _).
    destruct (ioN_letregion lab k R Ni No Hv Hp HR' HNin HNout) as (Hik & _ & _).
    assert (Hne : R ≠ Rout) by (intros ->; congruence).
    exists Ac. split_and!; [done|done|by rewrite Hth|done|]. apply cinv_mk; [done|done|].
    intros q Hq. rewrite <-(cinv_obs Ai Ni q Hc Hq). destruct (cone_inv q Hq) as [Hr _].
    rewrite (obs_proper _ _ _ q HA). apply obs_insert_ne. by rewrite Hr.
  Qed.

  (** *** Items cb:whole and cb:none, on each trace *)

  (** Item cb:none, given item cb:whole's conclusion on the trace. *)
  Lemma cone_out_gen t tr : TValid DD FD t → ClauseComplete t → IsExpOrPat (tconcl t) → IsTrace DD t tr →
    ∀ Ai Ni Ao No, jin (tconcl t) = Some Ai → nin (tconcl t) = Some Ni → jout (tconcl t) = Some Ao →
    nout (tconcl t) = Some No → judg_theta (tconcl t) !! Rout = Some τR → ¬ BindsIn t (loc_atom lout) →
    ConeInv DD Θc lout Ab Ai Ni → (∀ q, InCone DD Θc ρo q → ¬ writes q tr) → ConeInv DD Θc lout Ab Ao No.
  Proof.
    intros Hv Hcc He Ht Ai Ni Ao No Hin HNin Hout HNout HΘ Hb Hc Hq. pose proof Hc as (H1 & H2 & _).
    apply cinv_mk.
    - intros l Hl HlP. apply (Hq (loc_pos l) (proj1 HlP)). apply (nwg_trace t tr Hv Ht Ni No l HNin HNout Hl).
      intros l' Hl' Heq. apply (H1 l' Hl'). by rewrite Heq.
    - intros Hl. exact (pers_out t Ni No lout Hv Hcc He HNin HNout Hl H2 Hb).
    - intros q Hq'. rewrite <-(cinv_obs Ai Ni q Hc Hq'). destruct (cone_inv q Hq') as [Hr _].
      rewrite <-!(obs_node (judg_theta (tconcl t)) _ q HΘ Hr). symmetry.
      exact (trace_silent t tr q Hv Ht (Hq q Hq') Ai Ao Hin Hout).
  Qed.

  (** Item cb:whole: a trace writing a position of [𝒞] writes all of it. *)
  Theorem cone_W t tr : TValid DD FD t → ClauseComplete t → IsExpOrPat (tconcl t) → IsTrace DD t tr →
    ∀ Ai Ni, jin (tconcl t) = Some Ai → nin (tconcl t) = Some Ni → judg_theta (tconcl t) !! Rout = Some τR →
    ¬ BindsIn t (loc_atom lout) → ConeInv DD Θc lout Ab Ai Ni →
    ∀ q, InCone DD Θc ρo q → writes q tr → ∀ q', InCone DD Θc ρo q' → writes q' tr.
  Proof.
    intros Hv Hcc He Ht. revert Hv Hcc He.
    induction Ht as [lab ks Hl|lab k tr Hp _ IH|lab k tr Hp _ IH|lab k tr R Hp HR' _ IH
      |lab k0 k1 tr0 tr1 Hp Ht0 IH0 _ IH1|lab ks i k tr Hp Hi Hk _ IH];
      intros Hv Hcc He Ai Ni Hin HNin HΘ Hb Hc q Hq Hw q' Hq'; rewrite !tconcl_node in Hin, HNin, HΘ, He.
    - apply writes_own in Hw. apply writes_own. exact (proj1 (cone_block_rule lab ks Ai Ni Hv HΘ Hin HNin Hc) q Hw Hq q' Hq').
    - pose proof proj1 (cone_block_rule lab [k] Ai Ni Hv HΘ Hin HNin Hc) as Hblk.
      rewrite writes_app in Hw |- *. destruct (decide (OwnWrite DD lab ρo)) as [Ho|Ho].
      + left. apply writes_own. exact (Hblk ρo Ho cone_self q' Hq').
      + assert (Hmiss : ∀ q0, InCone DD Θc ρo q0 → ¬ OwnWrite DD lab q0)
          by (intros q0 Hq0 Hw0; apply Ho; exact (Hblk q0 Hw0 Hq0 ρo cone_self)).
        destruct Hw as [Hw|Hw]; [exfalso; apply (Hmiss q Hq); by apply writes_own|]. right.
        destruct (cone_pass_prefix lab k Ai Ni Hv Hp HΘ Hb Hin HNin Hc Hmiss) as (Ak & Nk & Hik & HNk & HΘk & Hck).
        exact (IH (TValid_child _ _ 0 k Hv eq_refl) (ClauseComplete_child _ _ 0 k Hcc eq_refl)
          (child_ep _ _ 0 k Hv He eq_refl) Ak Nk Hik HNk HΘk (λ H, Hb (BindsIn_child lab [k] 0 k _ eq_refl H)) Hck
          q Hq Hw q' Hq').
    - destruct (jout_of_jin _ _ Hin) as [Ao Hout]. destruct (nout_of_nin _ _ HNin) as [No HNout].
      destruct (io_pattern lab k Ai Ao Hv Hp Hin Hout) as (_ & Hth & Ac & Ak & Hi & HA & _ & _).
      destruct (ioN_pattern lab k Ni No Hv Hp HNin HNout) as [Hik _].
      exact (IH (TValid_child _ _ 0 k Hv eq_refl) (ClauseComplete_child _ _ 0 k Hcc eq_refl)
        (child_ep _ _ 0 k Hv He eq_refl) Ac Ni Hi Hik (eq_trans (f_equal (λ Θ, Θ !! Rout) Hth) HΘ)
        (λ H, Hb (BindsIn_child lab [k] 0 k _ eq_refl H)) (cinv_proper _ _ _ HA Hc) q Hq Hw q' Hq').
    - destruct (cone_pass_letregion lab k R Ai Ni Hv Hp HR' HΘ Hin HNin Hc) as (Ak & Hik & HNk & HΘk & HRne & Hck).
      destruct (cone_inv q Hq) as [Hr _]. destruct (cone_inv q' Hq') as [Hr' _].
      apply writes_erase in Hw; [|by rewrite Hr]. apply writes_erase; [by rewrite Hr'|].
      exact (IH (TValid_child _ _ 0 k Hv eq_refl) (ClauseComplete_child _ _ 0 k Hcc eq_refl)
        (child_ep _ _ 0 k Hv He eq_refl) Ak Ni Hik HNk HΘk (λ H, Hb (BindsIn_child lab [k] 0 k _ eq_refl H)) Hck
        q Hq Hw q' Hq').
    - destruct (jout_of_jin _ _ Hin) as [Ao Hout]. destruct (nout_of_nin _ _ HNin) as [No HNout].
      destruct (io_let lab k0 k1 Ai Ao Hv Hp Hin Hout)
        as (Hv0 & Hv1 & Hth0 & Hth1 & A0 & M0 & M1 & A1 & Hi0 & HA0 & Ho0 & Hi1 & HM & Ho1 & HA1).
      destruct (ioN_let lab k0 k1 Ni No Hv Hp HNin HNout) as (M & H0i & H0o & H1i & H1o).
      pose proof (ClauseComplete_child _ _ 0 k0 Hcc eq_refl) as Hcc0.
      pose proof (ClauseComplete_child _ _ 1 k1 Hcc eq_refl) as Hcc1.
      pose proof (child_ep _ _ 0 k0 Hv He eq_refl) as He0. pose proof (child_ep _ _ 1 k1 Hv He eq_refl) as He1.
      assert (HΘ0 : judg_theta (tconcl k0) !! Rout = Some τR) by (by rewrite Hth0).
      assert (HΘ1 : judg_theta (tconcl k1) !! Rout = Some τR) by (by rewrite Hth1).
      assert (Hb0 : ¬ BindsIn k0 (loc_atom lout)) by (intros H; apply Hb; by apply (BindsIn_child _ _ 0 k0)).
      assert (Hb1 : ¬ BindsIn k1 (loc_atom lout)) by (intros H; apply Hb; by apply (BindsIn_child _ _ 1 k1)).
      pose proof (cinv_proper _ _ _ HA0 Hc) as Hc0.
      rewrite writes_app in Hw |- *. destruct (decide (writes ρo tr0)) as [H0|H0].
      + left. exact (IH0 Hv0 Hcc0 He0 A0 Ni Hi0 H0i HΘ0 Hb0 Hc0 ρo cone_self H0 q' Hq').
      + assert (Hn0 : ∀ q0, InCone DD Θc ρo q0 → ¬ writes q0 tr0)
          by (intros q0 Hq0 Hw0; apply H0; exact (IH0 Hv0 Hcc0 He0 A0 Ni Hi0 H0i HΘ0 Hb0 Hc0 q0 Hq0 Hw0 ρo cone_self)).
        destruct Hw as [Hw|Hw]; [by destruct (Hn0 q Hq)|]. right.
        pose proof (cone_out_gen k0 tr0 Hv0 Hcc0 He0 Ht0 A0 Ni M0 M Hi0 H0i Ho0 H0o HΘ0 Hb0 Hc0 Hn0) as Hcm.
        exact (IH1 Hv1 Hcc1 He1 M1 M Hi1 H1i HΘ1 Hb1 (cinv_proper _ _ _ HM Hcm) q Hq Hw q' Hq').
    - destruct (jout_of_jin _ _ Hin) as [Ao Hout]. destruct (nout_of_nin _ _ HNin) as [No HNout].
      destruct (io_case lab ks i k Ai Ao Hv Hp Hi Hk Hin Hout) as (Hvk & Hth & Ac & Ak & Hi' & HA & _ & _).
      destruct (ioN_case lab ks i k Ni No Hv Hp Hi Hk HNin HNout) as [Hik _].
      exact (IH Hvk (ClauseComplete_child _ _ i k Hcc Hk) (child_ep _ _ i k Hv He Hk) Ac Ni Hi' Hik
        (eq_trans (f_equal (λ Θ, Θ !! Rout) Hth) HΘ) (λ H, Hb (BindsIn_child _ _ i k _ Hk H))
        (cinv_proper _ _ _ HA Hc) q Hq Hw q' Hq').
  Qed.

  (** Item cb:none: a trace not writing [ρ_out] ends where the three cone
      conditions still hold. *)
  Theorem cone_out t tr : TValid DD FD t → ClauseComplete t → IsExpOrPat (tconcl t) → IsTrace DD t tr →
    ∀ Ai Ni Ao No, jin (tconcl t) = Some Ai → nin (tconcl t) = Some Ni → jout (tconcl t) = Some Ao →
    nout (tconcl t) = Some No → judg_theta (tconcl t) !! Rout = Some τR → ¬ BindsIn t (loc_atom lout) →
    ConeInv DD Θc lout Ab Ai Ni → ¬ writes ρo tr → ConeInv DD Θc lout Ab Ao No.
  Proof.
    intros Hv Hcc He Ht Ai Ni Ao No Hin HNin Hout HNout HΘ Hb Hc Hρ.
    apply (cone_out_gen t tr Hv Hcc He Ht Ai Ni Ao No Hin HNin Hout HNout HΘ Hb Hc).
    intros q Hq Hw. apply Hρ. exact (cone_W t tr Hv Hcc He Ht Ai Ni Hin HNin HΘ Hb Hc q Hq Hw ρo cone_self).
  Qed.

  (** lem:cone-block, its three items. Item cb:rule at one node; items
      cb:whole and cb:none at a clause-complete derivation of an
      expression or clause judgment no [letloc] of which binds [L_out]. *)
  Theorem lem_cone_block :
    (∀ lab ks Ai Ni, TValid DD FD (RNode lab ks) → judg_theta (lconcl lab) !! Rout = Some τR →
       jin (lconcl lab) = Some Ai → nin (lconcl lab) = Some Ni → ConeInv DD Θc lout Ab Ai Ni →
       ∀ q, OwnWrite DD lab q → InCone DD Θc ρo q → ∀ q', InCone DD Θc ρo q' → OwnWrite DD lab q') ∧
    ∀ t Ai Ni Ao No, TValid DD FD t → ClauseComplete t → IsExpOrPat (tconcl t) →
      jin (tconcl t) = Some Ai → nin (tconcl t) = Some Ni → jout (tconcl t) = Some Ao → nout (tconcl t) = Some No →
      judg_theta (tconcl t) !! Rout = Some τR → ¬ BindsIn t (loc_atom lout) → ConeInv DD Θc lout Ab Ai Ni →
      (∀ q, InCone DD Θc ρo q → W DD t q → ∀ q', InCone DD Θc ρo q' → W DD t q') ∧
      ((∀ q, InCone DD Θc ρo q → ¬ W DD t q) → ConeInv DD Θc lout Ab Ao No).
  Proof.
    split.
    - intros lab ks Ai Ni Hv HΘ Hin HNin Hc. exact (proj1 (cone_block_rule lab ks Ai Ni Hv HΘ Hin HNin Hc)).
    - intros t Ai Ni Ao No Hv Hcc He Hin HNin Hout HNout HΘ Hb Hc. split.
      + intros q Hq (tr & Ht & Hw) q' Hq'. exists tr. split; [done|].
        exact (cone_W t tr Hv Hcc He Ht Ai Ni Hin HNin HΘ Hb Hc q Hq Hw q' Hq').
      + intros HnW. destruct (traces_nonempty (FD := FD) t Hv Hcc (proj1 (ExpOrPat_clause _) He)) as [tr Ht].
        apply (cone_out t tr Hv Hcc He Ht Ai Ni Ao No Hin HNin Hout HNout HΘ Hb Hc).
        intros Hw. apply (HnW ρo cone_self). by exists tr.
  Qed.

  (** *** After the call's last write (Lean [cone_quiet], [cone_last]) *)

  Lemma theta_child lab ks i k : TValid DD FD (RNode lab ks) → IsExpOrPat (lconcl lab) → ks !! i = Some k →
    judg_theta (lconcl lab) !! Rout = Some τR → judg_theta (tconcl k) !! Rout = Some τR.
  Proof. intros Hv He Hk HΘ. eapply lookup_weaken; [exact HΘ|]. by eapply child_theta_sub. Qed.

  (** With [π₀ ≠ []] and no input pending member in [𝒞], a trace not
      writing [ρ_out] writes nothing in [𝒞], and leaves no output pending
      member in [𝒞]. *)
  Theorem cone_quiet t tr : TValid DD FD t → IsExpOrPat (tconcl t) → IsTrace DD t tr →
    judg_theta (tconcl t) !! Rout = Some τR → pos_path ρo ≠ [] →
    ∀ Ni No, nin (tconcl t) = Some Ni → nout (tconcl t) = Some No →
    (∀ l, l ∈ Ni → ¬ InCone DD Θc ρo (loc_pos l)) → ¬ writes ρo tr →
    (∀ q, InCone DD Θc ρo q → ¬ writes q tr) ∧ (∀ l, l ∈ No → ¬ InCone DD Θc ρo (loc_pos l)).
  Proof.
    intros Hv He Ht. revert Hv He.
    induction Ht as [lab ks Hl|lab k tr Hp _ IH|lab k tr Hp _ IH|lab k tr R Hp HR' _ IH
      |lab k0 k1 tr0 tr1 Hp _ IH0 _ IH1|lab ks i k tr Hp Hi Hk _ IH];
      intros Hv He HΘ Hπ Ni No Hin Hout Hcl Hρ; rewrite !tconcl_node in He, HΘ, Hin, Hout.
    - assert (Hno : ¬ OwnWrite DD lab ρo) by (intros Hw; apply Hρ; by apply writes_own).
      pose proof (quiet_own lab ks Ni Hv HΘ Hin Hπ Hcl Hno) as Hown. split.
      + intros q Hq Hw. apply writes_own in Hw. by apply (Hown q Hw).
      + intros l Hl'. apply Hcl. by apply (ioN_leaf lab ks Ni No Hv Hl Hin Hout).
    - rewrite writes_app in Hρ. assert (Hno : ¬ OwnWrite DD lab ρo) by (intros Hw; apply Hρ; left; by apply writes_own).
      pose proof (quiet_own lab [k] Ni Hv HΘ Hin Hπ Hcl Hno) as Hown.
      destruct (ioN_prefix lab k Ni No Hv Hp Hin Hout) as (Nk & L & ρ & Hik & Hok & _ & Hadd).
      destruct (IH (TValid_child _ _ 0 k Hv eq_refl) (child_ep _ _ 0 k Hv He eq_refl) (theta_child _ _ 0 k Hv He eq_refl HΘ)
        Hπ Nk No Hik Hok) as [Hq' HN'].
      { intros x Hx. destruct (Hadd x Hx) as [Hx'|[_ Hw]]; [by apply Hcl|by apply Hown]. }
      { intros Hw. apply Hρ. by right. }
      split; [|done]. intros q Hq Hw. apply writes_app in Hw as [Hw|Hw]; [apply writes_own in Hw; by apply (Hown q Hw)|].
      by apply (Hq' q Hq).
    - destruct (ioN_pattern lab k Ni No Hv Hp Hin Hout) as [Hik Hok].
      exact (IH (TValid_child _ _ 0 k Hv eq_refl) (child_ep _ _ 0 k Hv He eq_refl) (theta_child _ _ 0 k Hv He eq_refl HΘ)
        Hπ Ni No Hik Hok Hcl Hρ).
    - destruct (ioN_letregion lab k R Ni No Hv Hp HR' Hin Hout) as (Hik & Hok & _).
      destruct (jin_of_nin _ _ Hin) as [Ai Hai]. destruct (jout_of_jin _ _ Hai) as [Ao Hao].
      destruct (io_letregion lab k R Ai Ao Hv Hp HR' Hai Hao) as (_ & HΘR & _).
      assert (Hne : ∀ q, InCone DD Θc ρo q → pos_region q ≠ R)
        by (intros q Hq HqR; destruct (cone_inv q Hq) as [Hr _]; congruence).
      destruct (IH (TValid_child _ _ 0 k Hv eq_refl) (child_ep _ _ 0 k Hv He eq_refl) (theta_child _ _ 0 k Hv He eq_refl HΘ)
        Hπ Ni No Hik Hok Hcl) as [Hq' HN'].
      { intros Hw. apply Hρ. apply writes_erase; [apply Hne, cone_self|done]. }
      split; [|done]. intros q Hq Hw. apply writes_erase in Hw; [by apply (Hq' q Hq)|by apply Hne].
    - destruct (ioN_let lab k0 k1 Ni No Hv Hp Hin Hout) as (M & H0i & H0o & H1i & H1o).
      rewrite writes_app in Hρ.
      destruct (IH0 (TValid_child _ _ 0 k0 Hv eq_refl) (child_ep _ _ 0 k0 Hv He eq_refl)
        (theta_child _ _ 0 k0 Hv He eq_refl HΘ) Hπ Ni M H0i H0o Hcl) as [Hq0 HN0]; [intros Hw; apply Hρ; by left|].
      destruct (IH1 (TValid_child _ _ 1 k1 Hv eq_refl) (child_ep _ _ 1 k1 Hv He eq_refl)
        (theta_child _ _ 1 k1 Hv He eq_refl HΘ) Hπ M No H1i H1o HN0) as [Hq1 HN1]; [intros Hw; apply Hρ; by right|].
      split; [|done]. intros q Hq Hw. apply writes_app in Hw as [Hw|Hw]; [by apply (Hq0 q Hq)|by apply (Hq1 q Hq)].
    - destruct (ioN_case lab ks i k Ni No Hv Hp Hi Hk Hin Hout) as [Hik Hok].
      exact (IH (TValid_child _ _ i k Hv Hk) (child_ep _ _ i k Hv He Hk) (theta_child _ _ i k Hv He Hk HΘ)
        Hπ Ni No Hik Hok Hcl Hρ).
  Qed.

  (** The last write of [ρ_out] installing [L_out] at a constructor: its
      destination stands strictly above [ρ_out]. *)
  Lemma last_data lab ks Ni Ao No :
    TValid DD FD (RNode lab ks) → rule_name (lrule lab) = NDataR → judg_theta (lconcl lab) !! Rout = Some τR →
    nin (lconcl lab) = Some Ni → jout (lconcl lab) = Some Ao → nout (lconcl lab) = Some No → lout ∉ Ni →
    OwnWrite DD lab ρo → obs_at DD (judg_theta (lconcl lab)) Ao ρo = Some (OLoc lout) →
    pos_path ρo ≠ [] ∧
    (∀ q, InCone DD Θc ρo q → obs_at DD (judg_theta (lconcl lab)) Ao q = Some (OLoc (MkLoc (loc_atom lout) q))) ∧
    (∀ x, x ∈ No → ¬ InCone DD Θc ρo (loc_pos x)).
  Proof.
    intros Hv Hn HΘ HNin Hout HNout Hl Hw Ho. shapes Hv; simpl in Hn; try discriminate.
    destruct G0 as [Γ0 Σ0 C0], Ω0 as [A0 N0 U0], Ω1 as [A1 N1 U1]. simpl in HΘ, HNin, Hout, HNout, Ho.
    injection HNin as <-. injection Hout as <-. injection HNout as <-.
    apply adequacy_Data in Hv as (Hr & _). pose proof Hr as Hr'. simpl in Hr'.
    destruct Hr' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & HlN & _ & _ & _ & _ & _ & _ & _ & HA & _).
    own2 Hw.
    destruct (a_desc DD Θ0 A0 (pos_region (loc_pos l)) (pos_path (loc_pos l)) (loc_atom l)) as [A2|] eqn:Hd; [|done].
    simpl in HA.
    assert (Hρr : pos_region (loc_pos l) = Rout) by (by apply bool_decide_eq_true in Hw as [? _]).
    assert (Hown : ∀ q, desc_set DD Θ0 (loc_pos l) q = true → obs_at DD Θ0 A1 q = Some (OLoc (MkLoc (loc_atom l) q))).
    { intros q Hq. rewrite <-(obs_proper _ _ _ q HA). by apply (desc_own A0 (loc_pos l) (loc_atom l) A2 q Hd). }
    pose proof (Hown ρo Hw) as Ho'. rewrite Ho in Ho'. injection Ho' as Hll.
    assert (Hatom : loc_atom lout = loc_atom l) by (by rewrite Hll).
    rewrite (desc_node _ _ ρo HΘ Hρr) in Hw.
    pose proof Hw as Hw'. apply bool_decide_eq_true in Hw' as [_ (τ1 & H1 & τd & πc & Htd & Hpc & Hπc)].
    assert (Hpne : πc ≠ []).
    { intros ->. rewrite app_nil_r in Hπc. apply Hl.
      assert (Hpos : loc_pos l = ρo).
      { rewrite <-(Pos_eta (loc_pos l)), <-(Pos_eta (loc_pos lout)). by rewrite Hρr, Hπc. }
      assert (l = lout) as <-; [|done]. rewrite Hll, <-Hpos. by destruct l. }
    split_and!.
    - rewrite Hπc. intros Hn'. apply app_eq_nil in Hn' as [_ Hn']. by apply Hpne.
    - intros q Hq. rewrite Hatom. apply Hown. rewrite (desc_node _ _ q HΘ Hρr). by apply (desc_sup _ Hw).
    - intros x Hx Hxc. pose proof (desc_sup _ Hw _ Hxc) as Hxd.
      apply bool_decide_eq_true in Hxd as [Hxr (τ2 & H2 & τd' & πq & Htd' & Hpq & Hπq)].
      rewrite H1 in H2. injection H2 as <-.
      destruct (cone_inv _ Hxc) as [_ (δ & _ & Hδ)].
      assert (Hqne : πq ≠ []).
      { intros ->. rewrite app_nil_r in Hπq. rewrite Hπq, Hπc in Hδ. rewrite <-app_assoc in Hδ.
        apply (f_equal length) in Hδ. rewrite !length_app in Hδ. destruct πc; [done|simpl in Hδ; lia]. }
      assert (HT : TyAt DD Θ0 (loc_pos l) τd').
      { exists τ1. split; [|done]. rewrite Hρr, HΘ. rewrite Hρr, HR in H1. by injection H1 as ->. }
      apply (lem_constructor_nursery_clear DD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ τd' πq x Hr HT Hpq Hqne Hx).
      unfold pos_extend. rewrite <-Hπq, <-Hxr. symmetry. apply Pos_eta.
  Qed.

  (** On a trace whose last write of [ρ_out] leaves [L_out] there at the
      output: [π₀ ≠ []], the output observes [L_out]'s own location on all
      of [𝒞], and the output pending set has no member in [𝒞]. *)
  Theorem cone_last t tr : TValid DD FD t → ClauseComplete t → IsExpOrPat (tconcl t) → IsTrace DD t tr →
    judg_theta (tconcl t) !! Rout = Some τR → ¬ BindsIn t (loc_atom lout) →
    ∀ Ni Ao No, nin (tconcl t) = Some Ni → jout (tconcl t) = Some Ao → nout (tconcl t) = Some No →
    lout ∉ Ni → writes ρo tr → obs_at DD Θc Ao ρo = Some (OLoc lout) →
    pos_path ρo ≠ [] ∧ (∀ q, InCone DD Θc ρo q → obs_at DD Θc Ao q = Some (OLoc (MkLoc (loc_atom lout) q))) ∧
    (∀ x, x ∈ No → ¬ InCone DD Θc ρo (loc_pos x)).
  Proof.
    intros Hv Hcc He Ht. revert Hv Hcc He.
    induction Ht as [lab ks Hlf|lab k tr Hp Hkt IH|lab k tr Hp _ IH|lab k tr R Hp HR' _ IH
      |lab k0 k1 tr0 tr1 Hp Ht0 IH0 Ht1 IH1|lab ks i k tr Hp Hi Hk _ IH];
      intros Hv Hcc He HΘ Hb Ni Ao No Hin Hout HNout Hl Hw Ho; rewrite !tconcl_node in He, HΘ, Hin, Hout, HNout;
      destruct (jin_of_jout _ _ Hout) as [Ai Hai].
    - apply writes_own in Hw.
      assert (Hn : rule_name (lrule lab) = NDataR).
      { pose proof (OwnWrite_writer _ _ _ Hw) as Hwr. unfold writer_rule, prefix_rule, leaf_rule in *.
        destruct Hlf as [H|[H|[H|H]]]; rewrite H in Hwr; [| | |done];
          repeat match type of Hwr with _ ∨ _ => destruct Hwr as [Hwr|Hwr] end; discriminate. }
      rewrite <-(obs_node _ Ao ρo HΘ eq_refl) in Ho.
      destruct (last_data lab ks Ni Ao No Hv Hn HΘ Hin Hout HNout Hl Hw Ho) as (Hπ & Hq & HN).
      split_and!; [done| |done]. intros q Hq'. destruct (cone_inv q Hq') as [Hr _].
      rewrite <-(obs_node _ Ao q HΘ Hr). by apply Hq.
    - destruct (io_prefix lab k Ai Ao Hv Hp Hai Hout) as (Hk & Hth & Ac & Ak & Hi & HA & Hok & HAk).
      destruct (ioN_prefix lab k Ni No Hv Hp Hin HNout) as (Nk & L & ρ & Hik & HNok & Hlb & Hadd).
      destruct (decide (writes ρo tr)) as [Hw'|Hw'].
      + assert (Hlk : lout ∉ Nk).
        { intros Hx. destruct (Hadd lout Hx) as [Hx'|[Ha _]]; [done|]. apply Hb. rewrite Ha. by apply (BindsIn_root _ _ _ ρ). }
        destruct (IH Hk (ClauseComplete_child _ _ 0 k Hcc eq_refl) (child_ep _ _ 0 k Hv He eq_refl)
          (theta_child _ _ 0 k Hv He eq_refl HΘ) (λ H, Hb (BindsIn_child lab [k] 0 k _ eq_refl H)) Nk Ak No Hik Hok HNok
          Hlk Hw') as (Hπ & Hq & HN); [by rewrite (obs_proper _ _ _ ρo HAk)|].
        split_and!; [done| |done]. intros q Hq'. rewrite <-(obs_proper _ _ _ q HAk). by apply Hq.
      + exfalso. rewrite writes_app in Hw. destruct Hw as [Hw|]; [|done]. apply writes_own in Hw.
        destruct (installed_own (FD := FD) lab ρo (TValid_RuleConcl _ _ Hv) (or_introl Hp) Hw) as (L' & Hwa & Hinst).
        destruct (writer_atom_bind lab L' Hp Hwa) as [ρ' Hlb'].
        unfold installed in Hinst. destruct (local_update DD lab) as [A0|] eqn:HL; [|done]. simpl in HA, Hinst.
        pose proof (trace_silent k tr ρo Hk Hkt Hw' Ac Ak Hi Hok) as Hs. rewrite Hth in Hs.
        rewrite (obs_proper _ _ _ ρo HA), Hs, (obs_proper _ _ _ ρo HAk), (obs_node _ Ao ρo HΘ eq_refl), Ho in Hinst.
        injection Hinst as Hll. apply Hb. apply (BindsIn_root _ _ _ ρ'). by rewrite Hlb', Hll.
    - destruct (io_pattern lab k Ai Ao Hv Hp Hai Hout) as (Hk & Hth & Ac & Ak & Hi & HA & Hok & HAk).
      destruct (ioN_pattern lab k Ni No Hv Hp Hin HNout) as [Hik HNok].
      destruct (IH Hk (ClauseComplete_child _ _ 0 k Hcc eq_refl) (child_ep _ _ 0 k Hv He eq_refl)
        (theta_child _ _ 0 k Hv He eq_refl HΘ) (λ H, Hb (BindsIn_child lab [k] 0 k _ eq_refl H)) Ni Ak No Hik Hok HNok
        Hl Hw) as (Hπ & Hq & HN); [by rewrite (obs_proper _ _ _ ρo HAk)|].
      split_and!; [done| |done]. intros q Hq'. rewrite <-(obs_proper _ _ _ q HAk). by apply Hq.
    - destruct (io_letregion lab k R Ai Ao Hv Hp HR' Hai Hout) as (Hk & HΘR & _ & Ac & Ak & Hi & HA & Hok & HAk).
      destruct (ioN_letregion lab k R Ni No Hv Hp HR' Hin HNout) as (Hik & HNok & _).
      assert (Hne : ∀ q, InCone DD Θc ρo q → pos_region q ≠ R)
        by (intros q Hq HqR; destruct (cone_inv q Hq) as [Hr _]; congruence).
      assert (Hobs : ∀ q, InCone DD Θc ρo q → obs_at DD Θc Ao q = obs_at DD Θc Ak q).
      { intros q Hq. rewrite (obs_proper _ _ _ q HAk). by apply obs_delete_ne, Hne. }
      apply writes_erase in Hw; [|by apply Hne, cone_self].
      destruct (IH Hk (ClauseComplete_child _ _ 0 k Hcc eq_refl) (child_ep _ _ 0 k Hv He eq_refl)
        (theta_child _ _ 0 k Hv He eq_refl HΘ) (λ H, Hb (BindsIn_child lab [k] 0 k _ eq_refl H)) Ni Ak No Hik Hok HNok
        Hl Hw) as (Hπ & Hq & HN); [by rewrite <-Hobs; [|apply cone_self]|].
      split_and!; [done| |done]. intros q Hq'. rewrite Hobs; [by apply Hq|done].
    - destruct (io_let lab k0 k1 Ai Ao Hv Hp Hai Hout)
        as (Hv0 & Hv1 & Hth0 & Hth1 & A0 & M0 & M1 & A1 & Hi0 & HA0 & Ho0 & Hi1 & HM & Ho1 & HA1).
      destruct (ioN_let lab k0 k1 Ni No Hv Hp Hin HNout) as (M & H0i & H0o & H1i & H1o).
      pose proof (ClauseComplete_child _ _ 0 k0 Hcc eq_refl) as Hcc0.
      pose proof (ClauseComplete_child _ _ 1 k1 Hcc eq_refl) as Hcc1.
      pose proof (child_ep _ _ 0 k0 Hv He eq_refl) as He0. pose proof (child_ep _ _ 1 k1 Hv He eq_refl) as He1.
      assert (HΘ0 : judg_theta (tconcl k0) !! Rout = Some τR) by (by rewrite Hth0).
      assert (HΘ1 : judg_theta (tconcl k1) !! Rout = Some τR) by (by rewrite Hth1).
      assert (Hb0 : ¬ BindsIn k0 (loc_atom lout)) by (intros H; apply Hb; by apply (BindsIn_child _ _ 0 k0)).
      assert (Hb1 : ¬ BindsIn k1 (loc_atom lout)) by (intros H; apply Hb; by apply (BindsIn_child _ _ 1 k1)).
      assert (HlM : lout ∉ M) by (intros Hm; exact (pers_out k0 Ni M lout Hv0 Hcc0 He0 H0i H0o Hm Hl Hb0)).
      destruct (decide (writes ρo tr1)) as [H1|H1].
      + destruct (IH1 Hv1 Hcc1 He1 HΘ1 Hb1 M A1 No H1i Ho1 H1o HlM H1) as (Hπ & Hq & HN);
          [by rewrite (obs_proper _ _ _ ρo HA1)|].
        split_and!; [done| |done]. intros q Hq'. rewrite <-(obs_proper _ _ _ q HA1). by apply Hq.
      + rewrite writes_app in Hw. destruct Hw as [H0|]; [|done].
        assert (Hsil : ∀ q, InCone DD Θc ρo q → ¬ writes q tr1 → obs_at DD Θc M0 q = obs_at DD Θc Ao q).
        { intros q Hq Hnq. destruct (cone_inv q Hq) as [Hr _].
          rewrite (obs_proper _ _ _ q HM), <-(obs_proper _ _ _ q HA1), <-!(obs_node _ _ q HΘ1 Hr).
          exact (trace_silent k1 tr1 q Hv1 Ht1 Hnq M1 A1 Hi1 Ho1). }
        destruct (IH0 Hv0 Hcc0 He0 HΘ0 Hb0 Ni M0 M H0i Ho0 H0o Hl H0) as (Hπ & Hq0 & HN0);
          [by rewrite Hsil; [|apply cone_self|]|].
        destruct (cone_quiet k1 tr1 Hv1 He1 Ht1 HΘ1 Hπ M No H1i H1o HN0 H1) as [Hq1 HN1].
        split_and!; [done| |done]. intros q Hq'. rewrite <-Hsil; [by apply Hq0|done|by apply Hq1].
    - destruct (io_case lab ks i k Ai Ao Hv Hp Hi Hk Hai Hout) as (Hvk & Hth & Ac & Ak & Hi' & HA & Hok & HAk).
      destruct (ioN_case lab ks i k Ni No Hv Hp Hi Hk Hin HNout) as [Hik HNok].
      destruct (IH Hvk (ClauseComplete_child _ _ i k Hcc Hk) (child_ep _ _ i k Hv He Hk)
        (theta_child _ _ i k Hv He Hk HΘ) (λ H, Hb (BindsIn_child _ _ i k _ Hk H)) Ni Ak No Hik Hok HNok
        Hl Hw) as (Hπ & Hq & HN); [by rewrite (obs_proper _ _ _ ρo HAk)|].
      split_and!; [done| |done]. intros q Hq'. rewrite <-(obs_proper _ _ _ q HAk). by apply Hq.
  Qed.

  (** *** The induction along [MustAgree] (Lean [cone_main]) *)

  (** A key of [𝒞°] surviving into [MustAgree(D)] at a derivation whose
      input satisfies the three cone conditions is one [A_•] holds
      [L_out]'s own location at, and [π₀] is non-empty. *)
  Theorem cone_main t : TValid DD FD t → ClauseComplete t → IsExpOrPat (tconcl t) →
    ∀ Ai Ni, jin (tconcl t) = Some Ai → nin (tconcl t) = Some Ni → judg_theta (tconcl t) !! Rout = Some τR →
    ¬ BindsIn t (loc_atom lout) → ConeInv DD Θc lout Ab Ai Ni →
    ∀ q, MustAgree DD t q → InConeProper DD Θc ρo q →
    pos_path ρo ≠ [] ∧ obs_at DD Θc Ab q = Some (OLoc (MkLoc (loc_atom lout) q)).
  Proof.
    induction t as [lab ks IH] using rtree_ind'.
    intros Hv Hcc He Ai Ni Hin HNin HΘ Hb Hc q HM HqP. rewrite Forall_forall in IH.
    rewrite !tconcl_node in He, Hin, HNin, HΘ.
    assert (IHk : ∀ i k, ks !! i = Some k → ∀ Ak Nk, jin (tconcl k) = Some Ak → nin (tconcl k) = Some Nk →
      ConeInv DD Θc lout Ab Ak Nk → MustAgree DD k q →
      pos_path ρo ≠ [] ∧ obs_at DD Θc Ab q = Some (OLoc (MkLoc (loc_atom lout) q))).
    { intros i k Hk Ak Nk Hik HNk Hck HMk. refine (IH k (elem_of_list_lookup_2 _ _ _ Hk) _ _ _ Ak Nk Hik HNk _ _ Hck q HMk HqP).
      - by eapply TValid_child. - by eapply ClauseComplete_child. - by eapply child_ep.
      - by eapply theta_child. - intros H. apply Hb. by eapply BindsIn_child. }
    pose proof (cone_block_rule lab ks Ai Ni Hv HΘ Hin HNin Hc) as [Hblk Hrd].
    pose proof Hc as (H1 & H2 & _).
    destruct (jout_of_jin _ _ Hin) as [Ao Hout]. destruct (nout_of_nin _ _ HNin) as [No HNout].
    destruct (rule_class lab ks Hv He) as [Hl|[Hp|[Hp|[Hp|[Hp|Hp]]]]].
    - by destruct (Hrd q (MA_leaf lab ks q Hl HM)).
    - destruct (kids_one lab ks Hv (or_introl Hp)) as [k ->].
      destruct (MA_prefix lab k q Hp HM) as [Hr|[HMk Hnw]]; [by destruct (Hrd q Hr)|].
      destruct (decide (OwnWrite DD lab ρo)) as [Ho|Ho]; [by destruct (Hnw (Hblk ρo Ho cone_self q (proj1 HqP)))|].
      assert (Hmiss : ∀ q0, InCone DD Θc ρo q0 → ¬ OwnWrite DD lab q0)
        by (intros q0 Hq0 Hw0; apply Ho; exact (Hblk q0 Hw0 Hq0 ρo cone_self)).
      destruct (cone_pass_prefix lab k Ai Ni Hv Hp HΘ Hb Hin HNin Hc Hmiss) as (Ak & Nk & Hik & HNk & _ & Hck).
      exact (IHk 0 k eq_refl Ak Nk Hik HNk Hck HMk).
    - destruct (kids_one lab ks Hv (or_intror (or_introl Hp))) as [k ->].
      destruct (io_pattern lab k Ai Ao Hv Hp Hin Hout) as (_ & _ & Ac & Ak & Hi & HA & _ & _).
      destruct (ioN_pattern lab k Ni No Hv Hp HNin HNout) as [Hik _].
      exact (IHk 0 k eq_refl Ac Ni Hi Hik (cinv_proper _ _ _ HA Hc) (MA_pattern lab k q Hp HM)).
    - destruct (kids_one lab ks Hv (or_intror (or_intror Hp))) as [k ->].
      destruct (letregion_some lab [k] Hv Hp) as [R HR'].
      destruct (cone_pass_letregion lab k R Ai Ni Hv Hp HR' HΘ Hin HNin Hc) as (Ak & Hik & HNk & _ & _ & Hck).
      exact (IHk 0 k eq_refl Ak Ni Hik HNk Hck (MA_letregion lab k q Hp HM)).
    - destruct (kids_let lab ks Hv Hp) as (k0 & k1 & ->).
      destruct (io_let lab k0 k1 Ai Ao Hv Hp Hin Hout)
        as (Hv0 & Hv1 & Hth0 & Hth1 & A0 & M0 & M1 & A1 & Hi0 & HA0 & Ho0 & Hi1 & HM' & Ho1 & HA1).
      destruct (ioN_let lab k0 k1 Ni No Hv Hp HNin HNout) as (M & H0i & H0o & H1i & H1o).
      pose proof (cinv_proper _ _ _ HA0 Hc) as Hc0.
      destruct (MA_let lab k0 k1 q Hp HM) as [HM0|[HM1 HnW]]; [exact (IHk 0 k0 eq_refl A0 Ni Hi0 H0i Hc0 HM0)|].
      pose proof (ClauseComplete_child _ _ 0 k0 Hcc eq_refl) as Hcc0.
      pose proof (child_ep _ _ 0 k0 Hv He eq_refl) as He0.
      assert (HΘ0 : judg_theta (tconcl k0) !! Rout = Some τR) by (by rewrite Hth0).
      assert (Hb0 : ¬ BindsIn k0 (loc_atom lout)) by (intros H; apply Hb; by apply (BindsIn_child _ _ 0 k0)).
      destruct (traces_nonempty (FD := FD) k0 Hv0 Hcc0 (proj1 (ExpOrPat_clause _) He0)) as [tr0 Ht0].
      destruct (decide (writes ρo tr0)) as [Hw|Hw].
      + exfalso. apply HnW. exists tr0. split; [done|].
        exact (cone_W k0 tr0 Hv0 Hcc0 He0 Ht0 A0 Ni Hi0 H0i HΘ0 Hb0 Hc0 ρo cone_self Hw q (proj1 HqP)).
      + pose proof (cone_out k0 tr0 Hv0 Hcc0 He0 Ht0 A0 Ni M0 M Hi0 H0i Ho0 H0o HΘ0 Hb0 Hc0 Hw) as Hcm.
        exact (IHk 1 k1 eq_refl M1 M Hi1 H1i (cinv_proper _ _ _ HM' Hcm) HM1).
    - destruct (MA_case lab ks q Hp HM) as [(i & k & Hi & Hk & HMk)|HAs].
      + destruct (io_case lab ks i k Ai Ao Hv Hp Hi Hk Hin Hout) as (_ & _ & Ac & Ak & Hi' & HA & _ & _).
        destruct (ioN_case lab ks i k Ni No Hv Hp Hi Hk HNin HNout) as [Hik _].
        exact (IHk i k Hk Ac Ni Hi' Hik (cinv_proper _ _ _ HA Hc) HMk).
      + (* [q ∈ Asym]: a writing clause [ι] and, constructively, a silent one *)
        destruct HAs as [(ι & kι & Hι & Hkι & HWι) HnAll].
        assert (Hcore : ∀ κ kκ, 1 ≤ κ → ks !! κ = Some kκ → ¬ W DD kκ q →
          pos_path ρo ≠ [] ∧ obs_at DD Θc Ab q = Some (OLoc (MkLoc (loc_atom lout) q))).
        { intros κ kκ Hκ Hkκ HnWκ.
          assert (Hcl : ∀ i k, 1 ≤ i → ks !! i = Some k →
            ∃ Ac Ak, TValid DD FD k ∧ ClauseComplete k ∧ IsExpOrPat (tconcl k) ∧
              judg_theta (tconcl k) = judg_theta (lconcl lab) ∧ jin (tconcl k) = Some Ac ∧ nin (tconcl k) = Some Ni ∧
              jout (tconcl k) = Some Ak ∧ nout (tconcl k) = Some No ∧ AEnvEq Ak Ao ∧ ¬ BindsIn k (loc_atom lout) ∧
              ConeInv DD Θc lout Ab Ac Ni).
          { intros i k Hi Hk.
            destruct (io_case lab ks i k Ai Ao Hv Hp Hi Hk Hin Hout) as (Hvk & Hth & Ac & Ak & Hi' & HA & Hok & HAk).
            destruct (ioN_case lab ks i k Ni No Hv Hp Hi Hk HNin HNout) as [Hik HNok].
            exists Ac, Ak. split_and!; try done; [by eapply ClauseComplete_child|by eapply child_ep| |].
            - intros H. apply Hb. by eapply BindsIn_child.
            - by apply (cinv_proper _ _ _ HA Hc). }
          destruct (Hcl κ kκ Hκ Hkκ) as (Acκ & Akκ & Hvκ & Hccκ & Heκ & Hthκ & Hiκ & HNiκ & Hoκ & HNoκ & HAkκ & Hbκ & Hcκ).
          destruct (Hcl ι kι Hι Hkι) as (Acι & Akι & Hvι & Hccι & Heι & Hthι & Hiι & HNiι & Hoι & HNoι & HAkι & Hbι & Hcι).
          assert (HΘκ : judg_theta (tconcl kκ) !! Rout = Some τR) by (by rewrite Hthκ).
          assert (HΘι : judg_theta (tconcl kι) !! Rout = Some τR) by (by rewrite Hthι).
          (* the silent clause writes no position of 𝒞 *)
          assert (HnWρ : ¬ W DD kκ ρo).
          { intros (tr & Ht & Hw). apply HnWκ. exists tr. split; [done|].
            exact (cone_W kκ tr Hvκ Hccκ Heκ Ht Acκ Ni Hiκ HNiκ HΘκ Hbκ Hcκ ρo cone_self Hw q (proj1 HqP)). }
          pose proof (silent_clause_one (FD := FD) lab ks κ kκ ρo Ai Ao Hv Hp Hκ Hkκ Hccκ HnWρ Hin Hout) as Hsρ.
          pose proof (silent_clause_one (FD := FD) lab ks κ kκ q Ai Ao Hv Hp Hκ Hkκ Hccκ HnWκ Hin Hout) as Hsq.
          (* the writing clause writes ρ_out; its output observes L_out there *)
          destruct HWι as (tr & Ht & Hw).
          pose proof (cone_W kι tr Hvι Hccι Heι Ht Acι Ni Hiι HNiι HΘι Hbι Hcι q (proj1 HqP) Hw ρo cone_self) as Hwρ.
          assert (Hoρ : obs_at DD Θc Akι ρo = Some (OLoc lout)).
          { rewrite (obs_proper _ _ _ ρo HAkι), <-(obs_node _ Ao ρo HΘ eq_refl), <-Hsρ. exact (cinv_at_out _ Ai Ni HΘ Hc). }
          destruct (cone_last kι tr Hvι Hccι Heι Ht HΘι Hbι Ni Akι No HNiι Hoι HNoι H2 Hwρ Hoρ) as (Hπ & Hq & _).
          split; [done|]. destruct (cone_inv q (proj1 HqP)) as [Hr _].
          rewrite <-(cinv_obs Ai Ni q Hc (proj1 HqP)), <-(obs_node _ Ai q HΘ Hr), Hsq, (obs_node _ Ao q HΘ Hr),
            <-(obs_proper _ _ _ q HAkι). by apply Hq, HqP. }
        (* the goal is decidable; double negation over the finitely many clauses *)
        destruct (decide (pos_path ρo ≠ [] ∧ obs_at DD Θc Ab q = Some (OLoc (MkLoc (loc_atom lout) q))))
          as [HG|HnG]; [done|exfalso].
        refine (nn_forall_list (λ i k, 1 ≤ i → W DD k q) ks _ _).
        * intros κ kκ Hkκ HnP. destruct κ as [|κ']; [apply HnP; lia|].
          apply HnG. apply (Hcore (S κ') kκ ltac:(lia) Hkκ). intros HWκ. apply HnP. by intros _.
        * intros Hall. apply HnAll. intros i k Hi Hk. exact (Hall i k Hk Hi).
  Qed.
End cone.
