(** * The focused nodes of a contextual reduct package

    def:reduct-package's items rp:pending and the cone clause read "the node
    [D_B] of [D_step] the T-Let first-premise descent of [E]'s layer count
    reaches", and the node of item rp:typing's derivation [D''] at the same
    descent. The source states them by definite description: the package
    is attached to a reduction [E[r] → E[r'']] lifting a basic contraction
    under [E] (D-Ctx), and lem:descent makes both nodes exist.

    [ReductPackageAt] ([SoCal.Package]) is a standalone predicate. Like
    Lean's [ReductPackageAt] ([Package.lean]), it guards the two clauses by
    the nodes' presence ([subtree_at … = Some _]). It does not tie
    [D_step]'s subject to [E] or the reduct [e''] to [E]. At arbitrary
    arguments the guards can fail, and the clauses then hold vacuously
    ([package_vacuous_ctx]). That is a missing linkage of the standalone
    predicate's arguments, not a defect of the source contract. In Lean
    the step [B : BStep (E.fill r) … r … r'] ties [E] to [r], [PackageAt]
    ([Skeleton/Stmts.lean]) types [D''] at [E.fill r'], and
    [lem_preservation_core]'s own hypothesis types [D] at [E.fill r].

    [Linked] records only the subject equations: [E] is a context the two
    subjects share. It does not by itself pin [E] to the D-Ctx instance's
    context, since a prefix of that context is linked too. [LinkedStep]
    adds the actual basic step, read at the whole expression's context
    [F_out ∘ E] ([step_linked_step], [hole_linked_step]).

    This file keeps the predicate unchanged and adds the linkage as
    hypotheses ([Linked]: [D_step]'s subject is [E[r]], the reduct is
    [E[r'']]). Under it both nodes are derived:
    - [focus_nodes]: for valid trees of [E₁[r]] and [E₂[r'']] whose
      contexts have one address (one layer count), both nodes exist there,
      are valid, conclude expression judgments for [r] and [r''] at the
      roots' Θ and typing contexts, and expose their roots' inputs (up to
      pointwise equality at the allocation environment). The contexts need
      not be syntactically equal. [r] and [r''] may begin with [let], so
      [E] need not be maximal.
    - [package_focus]: from a linked package, the actual nodes, the pending
      update at the reduct node's input pending set (the package's [N'']),
      and the cone conditions relative to the actual original node's
      allocation input whenever their trigger holds. Every witness is
      derived from [D_step]'s validity, the package's own [D''] and the
      linkage. Nothing further is assumed.
    - [package_pending_iff]: under the linkage, the guarded rp:pending
      clause is equivalent to its explicit-witness form.
    - [package_focus_hole]: at the empty context the nodes are the roots.
      Every package proved so far (D-App, D-Let-Val, D-LetRegion,
      D-LetLoc-Start) is at the empty context ([ap_focus], [lv_focus],
      [lr_focus], [ls_focus]).
    - [package_vacuous_ctx], [linked_excludes]: a context whose address
      [D_step] lacks leaves both clauses vacuous at the standalone
      predicate. No linked package has such a context. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Syntax Results.Syntax Names Envs Resolve Traversal Deriv Chains Typing
  Results.Typing Admission Coherent Alloc StoreWF Package Results.Descent Dynamic.

(** ** The linkage a contextual reduction supplies *)

(** [D_step]'s subject is [E[r]] and the reduct is [E[r'']]: the D-Ctx
    instance [E[r] → E[r'']] the package is attached to. *)
Definition Linked (J : EJ) (e'' : Expr) (E : Ctx) (r r'' : Expr) : Prop :=
  ej_e J = fill E r ∧ e'' = fill E r''.

(** The linkage at an actual step. The basic step is read at the whole
    expression's context [F_out ∘ E]: its premises and its reduct read the
    footprint of [F_out[E[r]]]. The package's own context [E] is the part
    below its subject. At [F_out = []] this is the D-Ctx instance's context. *)
Definition LinkedStep DD FD (Θ : Theta) (S : Store) (M : MEnv) (J : EJ) (e'' : Expr) (Fout E : Ctx) (r r'' : Expr)
    (Θ' : Theta) (S' : Store) (M' : MEnv) : Prop :=
  BasicStep DD FD Θ S M (ctx_comp Fout E) r Θ' S' M' r'' ∧ Linked J e'' E r r''.

(** A contextual reduction gives it: [Step]'s one rule is D-Ctx. *)
Lemma step_linked DD FD Θ S M e Θ' S' M' e'' :
  Step DD FD (MkCfg Θ S M e) (MkCfg Θ' S' M' e'') →
  ∃ E r r'', BasicStep DD FD Θ S M E r Θ' S' M' r'' ∧ e = fill E r ∧ e'' = fill E r''.
Proof. inversion 1; subst. by eexists _, _, _. Qed.

(** A whole-expression step: [F_out = []]. *)
Lemma step_linked_step DD FD Θ S M Θ0 G Ω e τ Ωo Θ' S' M' e'' :
  Step DD FD (MkCfg Θ S M e) (MkCfg Θ' S' M' e'') →
  ∃ E r r'', LinkedStep DD FD Θ S M (MkEJ Θ0 G Ω e τ Ωo) e'' CHole E r r'' Θ' S' M'.
Proof. intros (E & r & r'' & Hb & -> & ->)%step_linked. exists E, r, r''. by split. Qed.

(** The proved packages' shape: the basic step at [F_out], the package at
    the empty context, its subject the redex. *)
Lemma hole_linked_step DD FD Θ S M Θ0 G Ω r τ Ωo Fout Θ' S' M' r'' :
  BasicStep DD FD Θ S M Fout r Θ' S' M' r'' →
  LinkedStep DD FD Θ S M (MkEJ Θ0 G Ω r τ Ωo) r'' Fout CHole r r'' Θ' S' M'.
Proof. intros H. split; [by rewrite ctx_comp_hole_r|done]. Qed.

(** ** Focused-node existence *)

Section focus.
  Context {DD : Decls} {FD : list FunDecl}.

  Theorem focus_nodes t t'' Θ G Ω E1 r τ Ω' Θ2 G2 Ω2 E2 r2 τ2 Ω2' :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω (fill E1 r) τ Ω') →
    TValid DD FD t'' → tconcl t'' = JExp (MkEJ Θ2 G2 Ω2 (fill E2 r2) τ2 Ω2') →
    ctx_addr E1 = ctx_addr E2 →
    ∃ k k'' Ωk tk Ωk' Ωk2 tk2 Ωk2',
      subtree_at t (ctx_addr E1) = Some k ∧ subtree_at t'' (ctx_addr E1) = Some k'' ∧
      TValid DD FD k ∧ TValid DD FD k'' ∧
      tconcl k = JExp (MkEJ Θ G Ωk r tk Ωk') ∧ tconcl k'' = JExp (MkEJ Θ2 G2 Ωk2 r2 tk2 Ωk2') ∧
      AlCtxEq Ωk Ω ∧ AlCtxEq Ωk2 Ω2 ∧ LetPath t (ctx_addr E1) ∧ LetPath t'' (ctx_addr E1).
  Proof.
    intros Hv Hc Hv2 Hc2 Haddr.
    destruct (descent_node (DD := DD) (FD := FD) E1 t Θ G Ω r τ Ω' Hv Hc) as (k & Ωk & tk & Ωk' & Hk & Hvk & Hck & HΩ & Hp).
    destruct (descent_node (DD := DD) (FD := FD) E2 t'' Θ2 G2 Ω2 r2 τ2 Ω2' Hv2 Hc2)
      as (k'' & Ωk2 & tk2 & Ωk2' & Hk2 & Hvk2 & Hck2 & HΩ2 & Hp2).
    rewrite <-Haddr in Hk2, Hp2.
    exists k, k'', Ωk, tk, Ωk', Ωk2, tk2, Ωk2'. by split_and!.
  Qed.

  (** At one context: its own address in both trees. *)
  Corollary focus_nodes_same t t'' Θ G Ω E r τ Ω' Θ2 G2 Ω2 r2 τ2 Ω2' :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω (fill E r) τ Ω') →
    TValid DD FD t'' → tconcl t'' = JExp (MkEJ Θ2 G2 Ω2 (fill E r2) τ2 Ω2') →
    ∃ k k'' Ωk tk Ωk' Ωk2 tk2 Ωk2',
      subtree_at t (ctx_addr E) = Some k ∧ subtree_at t'' (ctx_addr E) = Some k'' ∧
      TValid DD FD k ∧ TValid DD FD k'' ∧
      tconcl k = JExp (MkEJ Θ G Ωk r tk Ωk') ∧ tconcl k'' = JExp (MkEJ Θ2 G2 Ωk2 r2 tk2 Ωk2') ∧
      AlCtxEq Ωk Ω ∧ AlCtxEq Ωk2 Ω2.
  Proof.
    intros Hv Hc Hv2 Hc2. destruct (focus_nodes t t'' Θ G Ω E r τ Ω' Θ2 G2 Ω2 E r2 τ2 Ω2' Hv Hc Hv2 Hc2 eq_refl)
      as (k & k'' & Ωk & tk & Ωk' & Ωk2 & tk2 & Ωk2' & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & _).
    exists k, k'', Ωk, tk, Ωk', Ωk2, tk2, Ωk2'. by split_and!.
  Qed.
End focus.

(** ** The two contextual clauses of a package *)

Section clauses.
  Context {DD : Decls} {FD : list FunDecl}.

  (** The cone and pending clauses, read off a package. *)
  Lemma package_ctx_clauses b Dstep J Ntgt Utgt S M Θ'' S'' M'' e'' Fout E sd Σ'' C'' A'' N'' U'' A''' V D'' :
    ReductPackageAt DD FD b Dstep J Ntgt Utgt S M Θ'' S'' M'' e'' Fout E sd Σ'' C'' A'' N'' U'' A''' V D'' →
    TValid DD FD D'' ∧
    tconcl D'' = JExp (MkEJ Θ'' (MkTyCtx (tc_G (ej_ty J)) Σ'' C'') (MkAlCtx A'' N'' U'') e'' (rn_lty (sd_ren sd) (ej_t J))
      (MkAlCtx A''' (rn_locset (sd_ren sd) (ac_N (ej_out J))) (rn_locset (sd_ren sd) (ac_U (ej_out J)) ∪ V))) ∧
    (∀ lout DB, sd_callOut sd = Some lout → subtree_at Dstep (ctx_addr E) = Some DB →
       (∃ q, InConeProper DD Θ'' (loc_pos lout) q ∧ ¬ ObsEq DD Θ'' A''' (rn_aenv (sd_ren sd) (ac_A (ej_out J))) q) →
       ∃ jB, tconcl DB = JExp jB ∧
         ConeInv DD Θ'' lout (ac_A (ej_in jB)) (rn_aenv (sd_ren sd) (ac_A (ej_out J))) (rn_locset (sd_ren sd) (ac_N (ej_out J)))) ∧
    (∀ DB DB'' jB'', subtree_at Dstep (ctx_addr E) = Some DB → subtree_at D'' (ctx_addr E) = Some DB'' →
       tconcl DB'' = JExp jB'' → PendUp DD (sd_row sd) DB (ac_N (ej_in jB''))).
  Proof.
    unfold ReductPackageAt. cbv zeta.
    intros (_ & _ & Hv & Hc & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hcone & Hpend & _).
    by split_and!.
  Qed.

  (** A package attached to a contextual reduction: both focused nodes, the
      pending update at the reduct node's input pending set, and the cone
      conditions relative to the original node's allocation input. *)
  Theorem package_focus b Dstep Θ G Ω E r τ Ωo Ntgt Utgt S M Θ'' S'' M'' e'' r'' Fout sd
      Σ'' C'' A'' N'' U'' A''' V D'' :
    TValid DD FD Dstep → Linked (MkEJ Θ G Ω (fill E r) τ Ωo) e'' E r r'' →
    ReductPackageAt DD FD b Dstep (MkEJ Θ G Ω (fill E r) τ Ωo) Ntgt Utgt S M Θ'' S'' M'' e'' Fout E sd
      Σ'' C'' A'' N'' U'' A''' V D'' →
    ∃ DB DB'' ΩB tB ΩB' ΩB2 tB2 ΩB2',
      subtree_at Dstep (ctx_addr E) = Some DB ∧ subtree_at D'' (ctx_addr E) = Some DB'' ∧
      TValid DD FD DB ∧ TValid DD FD DB'' ∧
      tconcl DB = JExp (MkEJ Θ G ΩB r tB ΩB') ∧
      tconcl DB'' = JExp (MkEJ Θ'' (MkTyCtx (tc_G G) Σ'' C'') ΩB2 r'' tB2 ΩB2') ∧
      AlCtxEq ΩB Ω ∧ AlCtxEq ΩB2 (MkAlCtx A'' N'' U'') ∧
      (* rp:pending, at the actual nodes: the reduct node's input pending set is N'' *)
      PendUp DD (sd_row sd) DB (ac_N ΩB2) ∧ PendUp DD (sd_row sd) DB N'' ∧
      (* the cone conditions, relative to the actual original node's allocation input *)
      (∀ lout, sd_callOut sd = Some lout →
         (∃ q, InConeProper DD Θ'' (loc_pos lout) q ∧ ¬ ObsEq DD Θ'' A''' (rn_aenv (sd_ren sd) (ac_A Ωo)) q) →
         ConeInv DD Θ'' lout (ac_A ΩB) (rn_aenv (sd_ren sd) (ac_A Ωo)) (rn_locset (sd_ren sd) (ac_N Ωo))).
  Proof.
    intros Hv [Hs ->] Hpkg.
    assert (Hc : tconcl Dstep = JExp (MkEJ Θ G Ω (fill E r) τ Ωo))
      by (unfold ReductPackageAt in Hpkg; cbv zeta in Hpkg; exact (proj1 Hpkg)).
    destruct (package_ctx_clauses _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpkg) as (Hv'' & Hc'' & Hcone & Hpend).
    clear Hs. simpl in Hc''.
    destruct (focus_nodes_same (DD := DD) (FD := FD) Dstep D'' Θ G Ω E r τ Ωo Θ'' _ _ r'' _ _ Hv Hc Hv'' Hc'')
      as (DB & DB'' & ΩB & tB & ΩB' & ΩB2 & tB2 & ΩB2' & HDB & HDB'' & HvB & HvB'' & HcB & HcB'' & HΩB & HΩB2).
    exists DB, DB'', ΩB, tB, ΩB', ΩB2, tB2, ΩB2'.
    assert (HP : PendUp DD (sd_row sd) DB (ac_N ΩB2)) by exact (Hpend DB DB'' _ HDB HDB'' HcB'').
    split_and!; try done.
    - destruct HΩB2 as (_ & HN & _). rewrite HN in HP. exact HP.
    - intros lout Hl Htr. destruct (Hcone lout DB Hl HDB Htr) as (jB & HjB & Hci). rewrite HcB in HjB.
      injection HjB as <-. exact Hci.
  Qed.

  (** Under the linkage, the guarded rp:pending clause is its
      explicit-witness form. *)
  Theorem package_pending_iff Dstep D'' Θ G Ω E r τ Ωo Θ'' G'' Ω'' r'' τ'' Ωo'' row :
    TValid DD FD Dstep → tconcl Dstep = JExp (MkEJ Θ G Ω (fill E r) τ Ωo) →
    TValid DD FD D'' → tconcl D'' = JExp (MkEJ Θ'' G'' Ω'' (fill E r'') τ'' Ωo'') →
    (∀ DB DB'' jB'', subtree_at Dstep (ctx_addr E) = Some DB → subtree_at D'' (ctx_addr E) = Some DB'' →
       tconcl DB'' = JExp jB'' → PendUp DD row DB (ac_N (ej_in jB''))) ↔
    (∃ DB DB'' jB'', subtree_at Dstep (ctx_addr E) = Some DB ∧ subtree_at D'' (ctx_addr E) = Some DB'' ∧
       tconcl DB'' = JExp jB'' ∧ PendUp DD row DB (ac_N (ej_in jB''))).
  Proof.
    intros Hv Hc Hv'' Hc''.
    destruct (focus_nodes_same (DD := DD) (FD := FD) Dstep D'' Θ G Ω E r τ Ωo Θ'' G'' Ω'' r'' τ'' Ωo'' Hv Hc Hv'' Hc'')
      as (DB & DB'' & ΩB & tB & ΩB' & ΩB2 & tB2 & ΩB2' & HDB & HDB'' & _ & _ & _ & HcB'' & _ & _).
    split.
    - intros H. exists DB, DB'', (MkEJ Θ'' G'' ΩB2 r'' tB2 ΩB2'). split_and!; [done|done|done|]. exact (H DB DB'' _ HDB HDB'' HcB'').
    - intros (DB1 & DB1'' & jB1 & H1 & H2 & H3 & HP) DB0 DB0'' jB0 H1' H2' H3'.
      rewrite H1 in H1'. injection H1' as <-. rewrite H2 in H2'. injection H2' as <-. rewrite H3 in H3'.
      injection H3' as <-. exact HP.
  Qed.

  (** ** The empty context *)

  (** At [E = []] both nodes are the roots, with no validity needed. *)
  Theorem package_focus_hole b Dstep J Ntgt Utgt S M Θ'' S'' M'' e'' Fout sd Σ'' C'' A'' N'' U'' A''' V D'' :
    ReductPackageAt DD FD b Dstep J Ntgt Utgt S M Θ'' S'' M'' e'' Fout CHole sd Σ'' C'' A'' N'' U'' A''' V D'' →
    subtree_at Dstep (ctx_addr CHole) = Some Dstep ∧ subtree_at D'' (ctx_addr CHole) = Some D'' ∧
    PendUp DD (sd_row sd) Dstep N'' ∧
    (∀ lout, sd_callOut sd = Some lout →
       (∃ q, InConeProper DD Θ'' (loc_pos lout) q ∧ ¬ ObsEq DD Θ'' A''' (rn_aenv (sd_ren sd) (ac_A (ej_out J))) q) →
       ConeInv DD Θ'' lout (ac_A (ej_in J)) (rn_aenv (sd_ren sd) (ac_A (ej_out J))) (rn_locset (sd_ren sd) (ac_N (ej_out J)))).
  Proof.
    intros Hpkg. assert (Hc : tconcl Dstep = JExp J) by (unfold ReductPackageAt in Hpkg; cbv zeta in Hpkg; exact (proj1 Hpkg)).
    destruct (package_ctx_clauses _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpkg) as (_ & Hc'' & Hcone & Hpend).
    split_and!; [done|done| |].
    - exact (Hpend Dstep D'' _ eq_refl eq_refl Hc'').
    - intros lout Hl Htr. destruct (Hcone lout Dstep Hl eq_refl Htr) as (jB & HjB & Hci). rewrite Hc in HjB.
      injection HjB as <-. exact Hci.
  Qed.

  (** ** Vacuity at an unlinked standalone instance *)

  (** At a context whose address [D_step] lacks, both clauses hold of any
      package vacuously: the standalone predicate then holds at that
      context too. *)
  Theorem package_vacuous_ctx b Dstep J Ntgt Utgt S M Θ'' S'' M'' e'' Fout E E' sd Σ'' C'' A'' N'' U'' A''' V D'' :
    ReductPackageAt DD FD b Dstep J Ntgt Utgt S M Θ'' S'' M'' e'' Fout E sd Σ'' C'' A'' N'' U'' A''' V D'' →
    subtree_at Dstep (ctx_addr E') = None →
    ReductPackageAt DD FD b Dstep J Ntgt Utgt S M Θ'' S'' M'' e'' Fout E' sd Σ'' C'' A'' N'' U'' A''' V D''.
  Proof.
    unfold ReductPackageAt. cbv zeta. intros Hp Hnone.
    destruct Hp as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
      _ & _ & H21 & H22).
    split_and!; try done.
    - intros lout DB _ HDB. by rewrite Hnone in HDB.
    - intros DB DB'' jB'' HDB. by rewrite Hnone in HDB.
  Qed.

  (** No linked package has such a context: the linkage puts a node at its
      address in every valid [D_step]. *)
  Theorem linked_excludes Dstep Θ G Ω e τ Ωo E' :
    TValid DD FD Dstep → tconcl Dstep = JExp (MkEJ Θ G Ω e τ Ωo) → subtree_at Dstep (ctx_addr E') = None →
    ∀ r, e ≠ fill E' r.
  Proof.
    intros Hv Hc Hnone r ->. destruct (descent_node (DD := DD) (FD := FD) E' Dstep Θ G Ω r τ Ωo Hv Hc)
      as (k & _ & _ & _ & Hk & _). by rewrite Hnone in Hk.
  Qed.
End clauses.
