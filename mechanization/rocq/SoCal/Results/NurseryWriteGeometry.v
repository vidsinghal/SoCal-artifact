(** * lem:nursery-write-geometry (pending locations are introduced only at written allocation keys)

    TeX: [main-fragments/results/lem-nursery-write-geometry.tex] (+
    [.proof.tex]). Lean: [Results/NurseryWriteGeometry.lean]
    ([lem_nursery_write_geometry_own], [lem_nursery_write_geometry]).

    - The rule-local assertion ([lem_nursery_write_geometry_own]). A rule
      adds a member to [N] where its where-clause does ([RuleAddsN]):
      - at a premise, a member of the premise's input pending set outside
        the set the rule threads there ([LocalAdd], [ThreadN]). That set is
        the rule's own input, except at T-Let's continuation, which reads
        the first premise's output. T-Case's clauses read the shared input
        each, as separate branches. T-LetRegion's body reads the input
        unchanged, at its own extended [Θ];
      - at a leaf rule (T-Var, T-Concrete-Loc, T-App, T-DataConstructor), an
        output member outside its input.

      Such a member stands at the rule's own [OwnWrite], read at the node's
      own [Θ], and the rule is one of the four [letloc] rules, on its bound
      atom. A non-leaf rule's output is its premises' outputs ([ioN_prefix],
      [ioN_let], [ioN_case], [ioN_pattern], [ioN_letregion]), so no
      addition happens there. A zero-clause T-Case's output is
      unconstrained; part 2 excludes it by clause-completeness.
    - The derivation-level consequence, in two forms, with [W] and [W_all]
      kept apart:
      - [lem_nursery_write_geometry_all]: every trace writes [p]
        ([W_all]), at every valid derivation, clause-complete or not. This
        is the per-trace [nwg_trace] of [SoCal.Results.ConeBlock];
      - [lem_nursery_write_geometry]: the source's [p ∈ W(D)], at a
        clause-complete derivation. Clause-completeness supplies the one
        trace [W] needs ([traces_nonempty]). Without it the conclusion fails
        ([SoCal.Examples.AllocPosStep]).

      The write sets stay symbolic ([Traces]): [writes] reads one key of a
      block whose write set may be infinite. T-App's block is a read; only
      T-DataConstructor and the [letloc] rules write.
    - An observation on the consequence's hypothesis ([nwg_out_sub_in]): at a
      valid, clause-complete derivation of an expression judgment whose
      subject binds distinct atoms,
      the output pending set is contained in the input one
      ([pending_census] with [bound_not_pending]). There the hypothesis
      "the input holds no location at [p] while the output does" never
      holds.
    - The same at every expression node of a well-formed configuration's
      witness ([cfg_out_sub_in]). Binder uniqueness ([SinglyBoundAgainst],
      part of def:cfgwf) makes the root subject's atom binders distinct, and
      every node's subject is a subterm ([nodup_desc], [child_subject]).
      Without distinct binders, [N_out ⊆ N_in] is not proved here, and no
      clause-complete derivation is known where part 2's hypothesis holds. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Results.Syntax Decide Names
  Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Chains Typing Results.Typing Coherent
  Results.Coherent Results.AllocDomain Traces Results.Traces Effects Results.Effects Package Flow Results.Flow
  Results.OutputAtoms Results.Nursery Results.NurseryClear Results.ClaimFlow Results.TraceMap Results.TransportDefs
  Results.PendingOut Results.ConeBlock Admission StoreWF Results.BinderScope Results.CfgClause.

Lemma nin_JStat J Θ G Ω τ Ω' : JStat J = Some (Θ, G, Ω, τ, Ω') → nin J = Some (ac_N Ω).
Proof. destruct J; simpl; try discriminate; by intros [= _ _ <- _ _]. Qed.

Lemma nout_JStat J Θ G Ω τ Ω' : JStat J = Some (Θ, G, Ω, τ, Ω') → nout J = Some (ac_N Ω').
Proof. destruct J; simpl; try discriminate; by intros [= _ _ _ _ <-]. Qed.

Lemma nin_ExpClause J N : nin J = Some N → ExpClause J.
Proof. by destruct J. Qed.

(** At the first premise, every rule threads its own input. *)
Lemma ThreadN_0 s x : ThreadN s 0 x ↔ InN (rlabel s) x.
Proof. unfold ThreadN. repeat case_match; try done. Qed.

Section nwg.
  Context {DD : Decls} {FD : list FunDecl}.

  (** The members a rule's where-clause adds to [N]. *)
  Definition RuleAddsN (s : rtree TLabel) (x : Loc) : Prop :=
    (∃ i, LocalAdd s i x) ∨
    (leaf_rule (rule_name (lrule (rlabel s))) ∧
     ∃ N N', nin (tconcl s) = Some N ∧ nout (tconcl s) = Some N' ∧ x ∈ N' ∧ x ∉ N).

  (** lem:nursery-write-geometry, part 1. *)
  Theorem lem_nursery_write_geometry_own s x :
    TValid DD FD s → IsExpOrPat (tconcl s) → RuleAddsN s x →
    prefix_rule (rule_name (lrule (rlabel s))) ∧ (∃ ρ, letloc_bind (rlabel s) = Some (loc_atom x, ρ)) ∧
    OwnWrite DD (rlabel s) (loc_pos x).
  Proof.
    intros Hv He [[i Hadd]|(Hl & N & N' & Hi & Ho & Hx & Hn)].
    - destruct (nursery_intro (DD := DD) (FD := FD) s i x Hv He Hadd) as (ρ & Θ & G & Ω & τ & Ω' & Hb & Hs & _ & _).
      destruct s as [lab ks]. simpl in *.
      assert (Hp : prefix_rule (rule_name (lrule lab))).
      { unfold letloc_bind in Hb. destruct lab as [r J]; simpl in *.
        destruct r; simpl in Hb; try discriminate; unfold prefix_rule; simpl; tauto. }
      destruct (kids_one lab ks Hv (or_introl Hp)) as [k ->].
      destruct Hadd as (c & Θc & Gc & Ωc & τc & Oc & Hc & Hsc & Hxc & Hnt).
      destruct i as [|i]; [|by destruct i]. simpl in Hc. injection Hc as <-.
      rewrite ThreadN_0 in Hnt. simpl in Hnt.
      assert (HxN : x ∉ ac_N Ω) by (intros HxΩ; apply Hnt; by exists Θ, G, Ω, τ, Ω').
      destruct (ioN_prefix (DD := DD) (FD := FD) lab k (ac_N Ω) (ac_N Ω') Hv Hp (nin_JStat _ _ _ _ _ _ Hs)
        (nout_JStat _ _ _ _ _ _ Hs)) as (Nk & L & ρ' & Hik & _ & _ & Hadd').
      rewrite (nin_JStat _ _ _ _ _ _ Hsc) in Hik. injection Hik as <-.
      destruct (Hadd' x Hxc) as [Hx'|[_ Hw]]; [done|]. split_and!; [done|by exists ρ|done].
    - exfalso. destruct s as [lab ks]. apply Hn. exact (ioN_leaf (DD := DD) (FD := FD) lab ks N N' Hv Hl Hi Ho x Hx).
  Qed.

  (** Part 2 on every trace: [p ∈ W_all(D)], with no clause-completeness. *)
  Theorem lem_nursery_write_geometry_all t Ni No x :
    TValid DD FD t → nin (tconcl t) = Some Ni → nout (tconcl t) = Some No → x ∈ No →
    (∀ l', l' ∈ Ni → loc_pos l' ≠ loc_pos x) → W_all DD t (loc_pos x).
  Proof. intros Hv Hi Ho Hx Hno tr Ht. exact (nwg_trace t tr Hv Ht Ni No x Hi Ho Hx Hno). Qed.

  (** lem:nursery-write-geometry, part 2: [p ∈ W(D)] at a clause-complete
      derivation. *)
  Theorem lem_nursery_write_geometry t Ni No x :
    TValid DD FD t → ClauseComplete t → nin (tconcl t) = Some Ni → nout (tconcl t) = Some No → x ∈ No →
    (∀ l', l' ∈ Ni → loc_pos l' ≠ loc_pos x) → W DD t (loc_pos x).
  Proof.
    intros Hv Hcc Hi Ho Hx Hno.
    destruct (traces_nonempty (DD := DD) (FD := FD) t Hv Hcc (nin_ExpClause _ _ Hi)) as [tr Ht].
    exists tr. split; [done|]. exact (nwg_trace t tr Hv Ht Ni No x Hi Ho Hx Hno).
  Qed.

  (** The output pending set within the input one, at a clause-complete
      derivation whose subject binds distinct atoms. *)
  Theorem nwg_out_sub_in t Θ G Ω e τ Ω' :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') → NoDup (ab e) →
    ∀ x, x ∈ ac_N Ω' → x ∈ ac_N Ω.
  Proof.
    intros Hv Hcc Hc Hnd x Hx. destruct (census_at (FD := FD) t Θ G Ω e τ Ω' Hv Hcc Hc x Hx) as [|Hb]; [done|].
    exfalso. exact (BNP_exp (FD := FD) t Θ G Ω e τ Ω' Hv Hcc Hc Hnd x Hx Hb).
  Qed.

  (** Hence part 2's hypothesis fails there. *)
  Corollary nwg_hyp_fails t Θ G Ω e τ Ω' x :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') → NoDup (ab e) →
    x ∈ ac_N Ω' → ¬ ∀ l', l' ∈ ac_N Ω → loc_pos l' ≠ loc_pos x.
  Proof. intros Hv Hcc Hc Hnd Hx Hno. by apply (Hno x); [apply (nwg_out_sub_in t Θ G Ω e τ Ω')|]. Qed.
End nwg.

(** ** Atom binders down a derivation, and well-formed configurations *)

Lemma nodup_sub s i s' : NoDup (atoms_of (s_binders s)) → SubChild s i s' → NoDup (atoms_of (s_binders s')).
Proof.
  intros Hnd Hsub. destruct s as [e|[K bs e]]; simpl in Hsub.
  - destruct e as [v|f locs args|Kc ld args|x t e1 e2|l le e0|R τ e0|v pats]; simpl in Hsub; try contradiction.
    + destruct Hsub as (v & _ & ->). simpl. constructor.
    + destruct Hsub as (v & _ & ->). simpl. constructor.
    + change (NoDup (ab (ELet x t e1 e2))) in Hnd. rewrite (ab_let x t e1 e2) in Hnd.
      apply NoDup_app in Hnd as (H1 & _ & H2). by destruct Hsub as [[_ ->]|[_ ->]].
    + destruct Hsub as [_ ->]. change (NoDup (ab (ELetLoc l le e0))) in Hnd. rewrite (ab_letloc l le e0) in Hnd.
      by apply NoDup_cons in Hnd as [_ ?].
    + destruct Hsub as [_ ->]. change (NoDup (ab (ELetRegion R τ e0))) in Hnd. by rewrite (ab_letregion R τ e0) in Hnd.
    + destruct Hsub as [[_ ->]|(a & p & _ & Hp & ->)]; [simpl; constructor|].
      exact (abp_case_NoDup v pats a p Hp Hnd).
  - destruct Hsub as [_ ->]. change (NoDup (abp (PClause K bs e))) in Hnd. rewrite (abp_clause K bs e) in Hnd.
    by apply NoDup_app in Hnd as (_ & _ & ?).
Qed.

Section cfg.
  Context {DD : Decls} {FD : list FunDecl}.

  (** Distinct atom binders descend to every node. *)
  Theorem nodup_desc a : ∀ t lab s s',
    TValid DD FD t → ExpClause (tconcl t) → jsubj (tconcl t) = Some s → label_at t a = Some lab →
    jsubj (lconcl lab) = Some s' → NoDup (atoms_of (s_binders s)) → NoDup (atoms_of (s_binders s')).
  Proof.
    induction a as [|i a IH]; intros [lab0 ks] lab s s' Hv He Hs Hl Hs' Hnd.
    - unfold label_at in Hl. simpl in Hl. injection Hl as <-. unfold tconcl in Hs. simpl in Hs. rewrite Hs in Hs'.
      by injection Hs' as <-.
    - apply label_at_cons_inv in Hl as (k & Hk & Hl).
      destruct (child_subject (DD := DD) (FD := FD) lab0 ks i k Hv He Hk) as (s0 & s1 & Hs0 & Hs1 & Hsub).
      unfold tconcl in Hs. simpl in Hs. rewrite Hs in Hs0. injection Hs0 as <-.
      apply (IH k lab s1 s' (TValid_child _ _ _ _ Hv Hk) (TValid_child_expclause _ _ _ _ Hv He Hk) Hs1 Hl Hs').
      exact (nodup_sub _ _ _ Hnd Hsub).
  Qed.

  (** At every expression node of a well-formed configuration's witness,
      the output pending set lies within the input one. *)
  Theorem cfg_out_sub_in b Θ S M e τ t G Ω l Ω' a s Θa Ga Ωa ea τa Ωa' :
    CfgWFAt DD FD b Θ S M e τ t G Ω l Ω' → subtree_at t a = Some s →
    tconcl s = JExp (MkEJ Θa Ga Ωa ea τa Ωa') → ∀ x, x ∈ ac_N Ωa' → x ∈ ac_N Ωa.
  Proof.
    intros Hw Hs Hc. pose proof Hw as (_ & Hv & Ht & _ & (Hsb & _) & _).
    pose proof (CfgWFAt_clause_complete (DD := DD) (FD := FD) _ _ _ _ _ Hw) as Hcc.
    assert (Hnd0 : NoDup (ab e)) by (unfold sb_atoms in Hsb; by apply NoDup_app in Hsb as (? & _ & _)).
    assert (Hl : label_at t a = Some (rlabel s)) by (unfold label_at; by rewrite Hs).
    assert (Hnd : NoDup (ab ea)).
    { refine (nodup_desc a t (rlabel s) (SExp e) (SExp ea) Hv _ _ Hl _ Hnd0); [by rewrite Ht|by rewrite Ht|].
      unfold tconcl in Hc. by rewrite Hc. }
    apply (nwg_out_sub_in (DD := DD) (FD := FD) s Θa Ga Ωa ea τa Ωa'); [by eapply TValid_subtree|
      by eapply ClauseComplete_subtree|done|done].
  Qed.
End cfg.
