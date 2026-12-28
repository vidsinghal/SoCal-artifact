(** * The continuation's T-App value restriction: examples

    Labels. "complete application": a theorem of [Results.LEValue],
    [Results.LEValueRoot] or [Results.LEValueSite] applied with every
    hypothesis discharged at an actual valid, clause-complete derivation
    (for [le_tapp_nopred] / [le_carry_rooted]: also at the actual
    [BasicStep] with its [StepMeta] and an inner [ReductPackageAt] produced
    by a per-rule package theorem from a fully discharged [PresHyps]); its
    conclusion read concretely. "component": a lemma used on the way
    (validity, admission, the step), not a tested result. No contradiction
    test is stated.

    The new instance (sections "declarations" to "Items 4–5"): a fresh
    declaration list [P], [Tree], [Nat], [W = MkW Nat Tree] (both fields
    factored), [FD = [f]] with [Examples.TypingMore]'s
    [f : ∀_{L_f^{R_f}}. → Tree@L_f^{R_f}], boot [(R_w, L_w, W)], and the
    admitted program ([exlv2_admitted])
    [let x : Nat@L_w^{ρ₁} = (letloc L₁^{ρ₁} = advanceTags(L_w^{ρ₁}, Succ) in
       let z = Zero L₁^{ρ₁} in Succ L_w^{ρ₁} [z]) in
     let y : Tree@L_w^{ρ₂} = f [L_w^{ρ₂}] () in
     letloc w₁ = advanceField(L_w^{R_w}, MkW, 1, …) in letloc w₂ = advanceField(w₁, MkW, 2, …) in MkW L_w [x; y]],
    [ρ₁ = R_w.(MkW,1)], [ρ₂ = R_w.(MkW,2)]. The general rooted contract at
    the actual T-Let is the initial configuration's ([lem_initial_cfgwf_at],
    [exle_hole_hyps]; [E_out = □], [Q = ∅], [p = ε], [FD ≠ []]):
    [exlv2_hyps]. The first step is D-LetLoc-Advance-Tags at
    [M₀ = {L_w^{R_w} ↦ zeroCursor(W)}] ([exlv2_step], [exlv2_meta]); it adds
    [C(L_F^{ρ₁}) = advanceTags(L_w^{ρ₁}, Succ)], whose predecessor
    [L_w^{ρ₁}] is on the call's own output atom [L_w] (output [L_w^{ρ₂}],
    type [Tree], non-empty path [(Node,1)]).

    1. [exlv2_tapp_nopred] (complete application of [le_tapp_nopred]):
       [TAppNoPred DD C'' C D₂] for the actual continuation [D₂] at the
       inner package [lem_preservation_lt] produces ([exlv2_pkg], at
       [le_inner_hyps]' contract); [exlv2_tapp_read] reads it at the call
       ([[0]] in [D₂]), the path [(Node,1)] and the one added key
       [L_F^{ρ₁}] (pinned: every key [C''] adds is it).
    2. [exlv2_carry] (complete application of [le_carry_rooted], no value
       restriction supplied, [FD ≠ []], a real T-App in the continuation):
       the renaming [SR_atom L₁ L_F], the added entry, and the weakened
       renamed continuation valid and clause-complete.
       [exlv2_carry_rooted_Q], [exlv2_carry_rooted_outer] (complete
       applications at the instances of [SoCal.Examples.LERemoval] and
       [SoCal.Examples.StepMeta], [FD = []], where [SoCal.Examples.StepMeta]
       supplied [TAppNoPred] by hand): [Q = {R₉}] ([exle_hyps_ls]) and
       [E_out = let x = □ in x], [p = [0]] ([exsm_hyps_outer]), both with
       [Q' = {R₂}] and [C] really growing.
    3. Sites. [exlv2_site_tags] (complete application of [le_site_tags] at
       the program's Tags node [[0]], [ρ₁] off the root path, [p_K] the
       actual call [[1; 0]]; the redex-subtree-to-call flow from
       [le_first_before_second]): the constructor's destination atom is
       pinned to [L_w] by the root input, and the [Succ] at [[0; 0; 1]] is
       exhibited. [exlv2_site_field] (complete application of
       [le_site_field] at the Field node [[1; 1]], [L' = L_w]): the
       destination atom pinned to [L_w], the [MkW] at [[1; 1; 0; 0]]
       exhibited. [exlv2_la_site_after] (complete application of
       [le_site_after] at [Examples.PreservationLA]'s [exla_troot],
       [ρ = R_o.(MkBox,1)], [p_K = [0; 0]]): the parent alternative is
       refuted there by the root input ([Lc2] pending nowhere), so the
       theorem's witness is a chain-site constructor at [ρ].
    4. [exlv2_value] (complete application of [le_value_root] at the actual
       Tags step and the call): the predecessor [L_w^{ρ₁}] is not
       [L_w^{ρ₂.(Node,1)}].
    5. [exlv2_root] (complete applications of [le_call_root],
       [le_redex_root], [le_first_before_second], [le_out_free]): the call
       at [[1; 0]] of D_root, the redex at [[0]], every boundary below
       [[0]] flowing to [In([1; 0])], and [FreeAtom D_root L_w] from
       [le_out_free] with its premise holding (the predecessor's atom is the
       call's output atom).
    Nonempty inner focus. [exlv2_inner_focus] (complete applications of
    [le_call_root], [le_redex_root], [le_first_before_second],
    [le_out_free], [le_value_root], [le_site_tags]) on a second admitted
    program [P_B] with [E' = let u = □ in u]: [ctx_addr E' = [0]], the redex
    at [[0; 0]] of D_root, the call at [[1; 0]].

    Unmet / impossible.
    - A positive instance whose recorded predecessor is at a non-root
      position of a continuation call's output family is what
      [le_value_root] refutes; here the predecessor shares the call's atom
      and differs in position only.
    - [le_tapp_nopred] / [le_carry_rooted] at [E' ≠ □]: the inner package
      at a nonempty focus is a let package, not available; [P_B] exercises
      only the step-level results.
    - [le_value_root] at a Field or After step with a real T-App: the
      [FD ≠ []] contract here is an initial configuration's, whose first
      redex can only be a Tags at a constructor with no factored field
      (Field and After read a written location, [U = ∅] initially); no
      hand-built [PresHyps] at [FD ≠ []] exists. Field/After are exercised
      by the site lemmas only.
    - After's parent alternative ([ρ = ρ'.κ], destination atom [L']) as the
      theorem's actual witness: not constructed, and, by the unmechanized
      argument below, not reachable at a root that also satisfies scope
      discipline (as [le_value_root]'s does); [le_site_after] does not
      assume scope discipline (without it a second binder of [L] could make
      [L^{ρ'}] pending), and its proof takes the alternative from
      [lem_claim_site] without refuting it, so the alternative stays.
      [exlv2_la_site_after] refutes it from an instance fact. T-LetLoc-After puts the
      bound [L^ρ] into [N] (its family at [Desc(ρ)] only), its [l ∉ N']
      forces a write (a T-DataConstructor destination or a T-App output),
      which puts [L^ρ] into [U]; [ρ] is off the root path, so the root
      output's [U] at [ε] forces a consumption; [L^{ρ'}] is never pending
      (scope discipline: [L] has the one binder), so not as a factored
      field, and as a self-recursive chain argument its [after] entry (read
      through that binder) makes [L'^ρ] the preceding chain argument of the
      same constructor (the chain site). Two steps are left implicit here:
      [L^ρ]'s removal and consumption must be read on the branch of
      [le_site_after]'s first consumer, and [L'^ρ], on a free atom, is
      written at most once on that branch, so that first consumer is this
      chain-site constructor. (A prose argument from the rules' [N]/[U]
      updates, not mechanized.) *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Subst Resolve Results.Resolve
  Traversal Results.Traversal Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent Alloc Results.Alloc
  Admission Results.Admission Rename Dynamic Results.Dynamic StoreWF Results.StoreWF Package Prepare Results.Prepare
  Flow Results.Flow Chains Results.Chains Traces Results.Traces Results.InitCfg Results.ClaimFlow Results.Restriction
  Results.Descent Results.Rooted Results.PreservationLV Results.LTBridge Results.PreservationLT Results.LEScope
  Results.LECarry Results.LEKeyRestrict Results.LERemoval Results.StepMeta Results.LELinked Results.CallDisjoint
  Results.RootAtom Results.ClaimDescends Results.CallOutputStable Results.LEValueAscent Results.LEValueSite
  Results.LEValueRoot Results.LEValue Results.MapFresh Results.Weaken Results.LSBridge
  Examples.Foundations Examples.TypingLib Examples.Admission Examples.ResultRoot Examples.ClaimDescends
  Examples.AdvanceClaimBelow Examples.PreservationLT Examples.PreservationLV Examples.PreservationLS Examples.LECarry
  Examples.Typing Examples.TypingMore Examples.Flow Examples.LERemoval Examples.StepMeta Examples.PreservationLA.

(** ** A declaration list with a two-field factored record

    [data P = MkP], [data Tree = Leaf | Node P Tree Tree],
    [data Nat = Zero | Succ Nat], [data W = MkW Nat Tree] (both of [MkW]'s
    fields factored). *)

Notation exlv2_W := (MkTy 9).
Notation exlv2_MkW := (MkCon 9).
Notation exlv2_κ1 := (MkKey exlv2_MkW 1).
Notation exlv2_κ2 := (MkKey exlv2_MkW 2).

Definition exlv2_DD : Decls := [
  MkDataDecl P [(MkP, [])];
  MkDataDecl Tree [(Leaf, []); (Node, [P; Tree; Tree])];
  MkDataDecl Nat [(Zero, []); (Succ, [Nat])];
  MkDataDecl exlv2_W [(exlv2_MkW, [Nat; Tree])]
].

Definition exlv2_rank (τ : Ty) : nat := match ty_id τ with 9 => 2 | 1 => 1 | _ => 0 end.

Lemma exlv2_DD_Packs τ τ' : Packs exlv2_DD τ τ' → exlv2_rank τ' < exlv2_rank τ.
Proof.
  intros (K & τs & (d & Hd & Hn & Hc) & Hin & Hne). cbv delta [exlv2_DD] in Hd.
  list_mem Hd; simplify_eq/=; list_mem Hc; simplify_eq/=; list_mem Hin; simplify_eq/=;
    unfold exlv2_rank; cbn; lia || by destruct Hne.
Qed.

Theorem exlv2_DD_wf : WfDecl exlv2_DD.
Proof.
  split.
  - split; cbn; repeat (apply NoDup_cons; split; [set_solver|]); constructor.
  - intros d K τs τ' Hd Hc Hin. cbv delta [exlv2_DD] in Hd. list_mem Hd; simplify_eq/=; list_mem Hc; simplify_eq/=;
      list_mem Hin; simplify_eq/=; apply Declared_iff_names; cbn; set_solver.
  - intros d K τs Hd Hc. cbv delta [exlv2_DD] in Hd. list_mem Hd; simplify_eq/=; list_mem Hc; simplify_eq/=.
    + ordered 0.
    + ordered 0.
    + ordered 1.
    + ordered 0.
    + ordered 0.
    + ordered 2.
  - apply (Packs_acyclic_of_rank exlv2_rank), exlv2_DD_Packs.
  - intros d Hd. cbv delta [exlv2_DD] in Hd. list_mem Hd; simplify_eq/=; done.
Qed.

Lemma exlv2_paths_Nat π : PathOf exlv2_DD Nat π ↔ π = [].
Proof. rewrite <-(paths_of_spec _ _ exlv2_DD_wf). change (paths_of exlv2_DD Nat) with [@nil Key]. set_solver. Qed.

Lemma exlv2_paths_Tree π : PathOf exlv2_DD Tree π ↔ π = [] ∨ π = [κN1].
Proof. rewrite <-(paths_of_spec _ _ exlv2_DD_wf). change (paths_of exlv2_DD Tree) with [[]; [κN1]]. set_solver. Qed.

Lemma exlv2_paths_W π : PathOf exlv2_DD exlv2_W π ↔ π = [] ∨ π = [exlv2_κ1] ∨ π = [exlv2_κ2] ∨ π = [exlv2_κ2; κN1].
Proof.
  rewrite <-(paths_of_spec _ _ exlv2_DD_wf).
  change (paths_of exlv2_DD exlv2_W) with [[]; [exlv2_κ1]; [exlv2_κ2]; [exlv2_κ2; κN1]]. set_solver.
Qed.

Lemma exlv2_tof_1 : TypeOfField exlv2_DD exlv2_MkW 1 Nat.
Proof. apply (TypeOfField_of_InCtors exlv2_W _ [Nat; Tree]); [apply wf_names_unique, exlv2_DD_wf| |lia|done]. by_decide. Qed.

Lemma exlv2_tof_2 : TypeOfField exlv2_DD exlv2_MkW 2 Tree.
Proof. apply (TypeOfField_of_InCtors exlv2_W _ [Nat; Tree]); [apply wf_names_unique, exlv2_DD_wf| |lia|done]. by_decide. Qed.

Lemma exlv2_desc_1 q : Desc exlv2_DD exlv2_W [exlv2_κ1] q ↔ q = [exlv2_κ1].
Proof.
  split.
  - intros (τ & πc & Ht & Hp & ->). assert (τ = Nat) as ->.
    { apply (TypeAt_functional _ _ _ _ Ht). apply type_at_exact_spec. reflexivity. }
    apply exlv2_paths_Nat in Hp as ->. reflexivity.
  - intros ->. exists Nat, []. split_and!; [apply type_at_exact_spec; reflexivity|by apply exlv2_paths_Nat|reflexivity].
Qed.

(** [a_desc] at a singleton allocation environment, against a family given pointwise. *)
Lemma exlv2_desc Θ R τR f g π L :
  Θ !! R = Some τR → PathOf exlv2_DD τR π → (∀ q, fam_desc exlv2_DD τR π L f q = g q) →
  opt_rel AEnvEq (a_desc exlv2_DD Θ {[R := Started f]} R π L) (Some {[R := Started g]}).
Proof.
  intros HΘ Hp Hg.
  assert (a_desc exlv2_DD Θ {[R := Started f]} R π L =
    Some (<[R := Started (fam_desc exlv2_DD τR π L f)]> {[R := Started f]}))
    as -> by (apply a_desc_Some; eexists _, _; split_and!; [done|done|apply lookup_singleton|done]).
  simpl. rewrite insert_singleton. intros R'.
  destruct (decide (R' = R)) as [->|Hne]; [rewrite !lookup_singleton|by rewrite !lookup_singleton_ne].
  simpl. exact Hg.
Qed.

(** ** The admitted program

    Boot [(R_w, L_w, W)]; [f] is [Examples.TypingMore]'s
    [f : ∀_{L_f^{R_f}}. → Tree@L_f^{R_f} = Leaf L_f^{R_f}]. With
    [ρ₁ = R_w.(MkW,1)], [ρ₂ = R_w.(MkW,2)]:
    [let x : Nat@L_w^{ρ₁} = (letloc L₁^{ρ₁} = advanceTags(L_w^{ρ₁}, Succ) in
                             let z : Nat@L₁^{ρ₁} = Zero L₁^{ρ₁} in Succ L_w^{ρ₁} [z]) in
     let y : Tree@L_w^{ρ₂} = f [L_w^{ρ₂}] () in
     letloc w₁^{R_w} = advanceField(L_w^{R_w}, MkW, 1, Nat@L_w^{ρ₁}) in
     letloc w₂^{R_w} = advanceField(w₁^{R_w}, MkW, 2, Tree@L_w^{ρ₂}) in MkW L_w^{R_w} [x; y]]. *)

Notation exlv2_Rw := (MkRegion 501).
Notation exlv2_Lw := (MkAtom 501).
Notation exlv2_L1 := (MkAtom 502).
Notation exlv2_w1 := (MkAtom 503).
Notation exlv2_w2 := (MkAtom 504).
Notation exlv2_LF := (MkAtom 510).
Notation exlv2_x := (MkVar 501).
Notation exlv2_z := (MkVar 502).
Notation exlv2_y := (MkVar 503).
Notation exlv2_u := (MkVar 504).

Notation exlv2_ρ0 := (MkPos exlv2_Rw []).
Notation exlv2_ρ1 := (MkPos exlv2_Rw [exlv2_κ1]).
Notation exlv2_ρ2 := (MkPos exlv2_Rw [exlv2_κ2]).
Notation exlv2_ρ2N := (MkPos exlv2_Rw [exlv2_κ2; κN1]).
Notation exlv2_l0 := (MkLoc exlv2_Lw exlv2_ρ0).
Notation exlv2_l1 := (MkLoc exlv2_Lw exlv2_ρ1).
Notation exlv2_l2 := (MkLoc exlv2_Lw exlv2_ρ2).
Notation exlv2_l2N := (MkLoc exlv2_Lw exlv2_ρ2N).
Notation exlv2_k1 := (MkLoc exlv2_L1 exlv2_ρ1).
Notation exlv2_q1 := (MkLoc exlv2_w1 exlv2_ρ0).
Notation exlv2_q2 := (MkLoc exlv2_w2 exlv2_ρ0).
Notation exlv2_kF := (MkLoc exlv2_LF exlv2_ρ1).

Definition exlv2_Θ : Theta := {[Rf := Tree; exlv2_Rw := exlv2_W]}.
Definition exlv2_f0 : Family := fam_const exlv2_DD exlv2_W exlv2_Lw.
Definition exlv2_A0 : AEnv := {[exlv2_Rw := Started exlv2_f0]}.
Definition exlv2_A1 : AEnv := {[exlv2_Rw := Started (fam_point exlv2_f0 [exlv2_κ1] exlv2_L1)]}.
Definition exlv2_A4 : AEnv := {[exlv2_Rw := Started (fam_point exlv2_f0 [] exlv2_w1)]}.
Definition exlv2_A5 : AEnv := {[exlv2_Rw := Started (fam_point (fam_point exlv2_f0 [] exlv2_w1) [] exlv2_w2)]}.

Definition exlv2_C0 : CEnv := {[exlv2_l0 := LStart exlv2_Rw exlv2_W]}.
Definition exlv2_Ct : CEnv := <[exlv2_k1 := LAdvTags exlv2_l1 Succ]> exlv2_C0.
Definition exlv2_C4 : CEnv := <[exlv2_q1 := LAdvField exlv2_l0 exlv2_MkW 1 (MkLTy Nat exlv2_l1)]> exlv2_C0.
Definition exlv2_C5 : CEnv := <[exlv2_q2 := LAdvField exlv2_q1 exlv2_MkW 2 (MkLTy Tree exlv2_l2)]> exlv2_C4.

Definition exlv2_N0 : LocSet := {[exlv2_l0; exlv2_l1; exlv2_l2; exlv2_l2N]}.
Definition exlv2_Nt : LocSet := {[exlv2_l0; exlv2_l1; exlv2_l2; exlv2_l2N; exlv2_k1]}.
Definition exlv2_N1 : LocSet := {[exlv2_l0; exlv2_l2; exlv2_l2N]}.
Definition exlv2_Ne : LocSet := {[exlv2_l0]}.
Definition exlv2_N4 : LocSet := exlv2_Ne ∪ {[exlv2_q1]}.
Definition exlv2_N5 : LocSet := exlv2_N4 ∪ {[exlv2_q2]}.
Definition exlv2_U1 : LocSet := {[exlv2_l1]}.
Definition exlv2_U2 : LocSet := exlv2_U1 ∪ {[exlv2_l2]}.
Definition exlv2_Uf : LocSet := {[exlv2_l0]}.

Definition exlv2_Γ2 : TEnv := <[exlv2_x := MkLTy Nat exlv2_l1]> ∅.
Definition exlv2_Σ2 : LocSet := ∅ ∪ {[exlv2_l1]}.
Definition exlv2_Γ3 : TEnv := <[exlv2_y := MkLTy Tree exlv2_l2]> exlv2_Γ2.
Definition exlv2_Σ3 : LocSet := exlv2_Σ2 ∪ {[exlv2_l2]}.

Definition exlv2_G0 : TyCtx := MkTyCtx ∅ ∅ exlv2_C0.
Definition exlv2_Gt : TyCtx := MkTyCtx ∅ ∅ exlv2_Ct.
Definition exlv2_Gz : TyCtx := MkTyCtx (<[exlv2_z := MkLTy Nat exlv2_k1]> ∅) (∅ ∪ {[exlv2_k1]}) exlv2_Ct.
Definition exlv2_G2 : TyCtx := MkTyCtx exlv2_Γ2 exlv2_Σ2 exlv2_C0.
Definition exlv2_G3 : TyCtx := MkTyCtx exlv2_Γ3 exlv2_Σ3 exlv2_C0.
Definition exlv2_G4 : TyCtx := MkTyCtx exlv2_Γ3 exlv2_Σ3 exlv2_C4.
Definition exlv2_G5 : TyCtx := MkTyCtx exlv2_Γ3 exlv2_Σ3 exlv2_C5.

Definition exlv2_Ω0 : AlCtx := MkAlCtx exlv2_A0 exlv2_N0 ∅.
Definition exlv2_Ωt : AlCtx := MkAlCtx exlv2_A1 exlv2_Nt ∅.
Definition exlv2_Ωz : AlCtx := MkAlCtx exlv2_A1 exlv2_N0 {[exlv2_k1]}.
Definition exlv2_Ω1 : AlCtx := MkAlCtx exlv2_A0 exlv2_N1 exlv2_U1.
Definition exlv2_Ω2 : AlCtx := MkAlCtx exlv2_A0 exlv2_Ne exlv2_U2.
Definition exlv2_Ω4 : AlCtx := MkAlCtx exlv2_A4 exlv2_N4 exlv2_U2.
Definition exlv2_Ω5 : AlCtx := MkAlCtx exlv2_A5 exlv2_N5 exlv2_U2.
Definition exlv2_Ωf : AlCtx := MkAlCtx exlv2_A0 ∅ exlv2_Uf.

Definition exlv2_t1 : LTy := MkLTy Nat exlv2_l1.
Definition exlv2_tW : LTy := MkLTy exlv2_W exlv2_l0.

Definition exlv2_e0 : Expr := ELet exlv2_z (MkLTy Nat exlv2_k1) (EData Zero exlv2_k1 []) (EData Succ exlv2_l1 [VVar exlv2_z]).
Definition exlv2_r : Expr := ELetLoc exlv2_k1 (LAdvTags exlv2_l1 Succ) exlv2_e0.
Definition exlv2_e5 : Expr := EData exlv2_MkW exlv2_l0 [VVar exlv2_x; VVar exlv2_y].
Definition exlv2_e4 : Expr := ELetLoc exlv2_q2 (LAdvField exlv2_q1 exlv2_MkW 2 (MkLTy Tree exlv2_l2)) exlv2_e5.
Definition exlv2_e3 : Expr := ELetLoc exlv2_q1 (LAdvField exlv2_l0 exlv2_MkW 1 (MkLTy Nat exlv2_l1)) exlv2_e4.
Definition exlv2_call : Expr := EApp vf [exlv2_l2] [].
Definition exlv2_e2 : Expr := ELet exlv2_y (MkLTy Tree exlv2_l2) exlv2_call exlv2_e3.
Definition exlv2_main : Expr := ELet exlv2_x exlv2_t1 exlv2_r exlv2_e2.

Definition exlv2_tzero : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ exlv2_Θ exlv2_Gt exlv2_Ωt (EData Zero exlv2_k1 []) (MkLTy Nat exlv2_k1) exlv2_Ωz).
Definition exlv2_tvz : rtree TLabel :=
  leaf RVar (MkEJ exlv2_Θ exlv2_Gz exlv2_Ωz (EVal (VVar exlv2_z)) (MkLTy Nat exlv2_k1) exlv2_Ωz).
Definition exlv2_tsucc : rtree TLabel :=
  RNode (MkTLabel (RData [Nat] [] [exlv2_L1])
    (JExp (MkEJ exlv2_Θ exlv2_Gz exlv2_Ωz (EData Succ exlv2_l1 [VVar exlv2_z]) exlv2_t1 exlv2_Ω1))) [exlv2_tvz].
Definition exlv2_tletz : rtree TLabel :=
  RNode (MkTLabel (RLet exlv2_Ωz) (JExp (MkEJ exlv2_Θ exlv2_Gt exlv2_Ωt exlv2_e0 exlv2_t1 exlv2_Ω1)))
    [exlv2_tzero; exlv2_tsucc].
Definition exlv2_ttags : rtree TLabel :=
  RNode (MkTLabel (RTags [Nat] exlv2_Lw) (JExp (MkEJ exlv2_Θ exlv2_G0 exlv2_Ω0 exlv2_r exlv2_t1 exlv2_Ω1)))
    [exlv2_tletz].
Definition exlv2_tcall : rtree TLabel :=
  leaf (RApp ts_f [] body_f) (MkEJ exlv2_Θ exlv2_G2 exlv2_Ω1 exlv2_call (MkLTy Tree exlv2_l2) exlv2_Ω2).
Definition exlv2_tvx : rtree TLabel :=
  leaf RVar (MkEJ exlv2_Θ exlv2_G5 exlv2_Ω5 (EVal (VVar exlv2_x)) exlv2_t1 exlv2_Ω5).
Definition exlv2_tvy : rtree TLabel :=
  leaf RVar (MkEJ exlv2_Θ exlv2_G5 exlv2_Ω5 (EVal (VVar exlv2_y)) (MkLTy Tree exlv2_l2) exlv2_Ω5).
Definition exlv2_tmkw : rtree TLabel :=
  RNode (MkTLabel (RData [Nat; Tree] [exlv2_w1; exlv2_w2] [])
    (JExp (MkEJ exlv2_Θ exlv2_G5 exlv2_Ω5 exlv2_e5 exlv2_tW exlv2_Ωf))) [exlv2_tvx; exlv2_tvy].
Definition exlv2_tf2 : rtree TLabel :=
  RNode (MkTLabel RField (JExp (MkEJ exlv2_Θ exlv2_G4 exlv2_Ω4 exlv2_e4 exlv2_tW exlv2_Ωf))) [exlv2_tmkw].
Definition exlv2_tf1 : rtree TLabel :=
  RNode (MkTLabel RField (JExp (MkEJ exlv2_Θ exlv2_G3 exlv2_Ω2 exlv2_e3 exlv2_tW exlv2_Ωf))) [exlv2_tf2].
Definition exlv2_tlety : rtree TLabel :=
  RNode (MkTLabel (RLet exlv2_Ω2) (JExp (MkEJ exlv2_Θ exlv2_G2 exlv2_Ω1 exlv2_e2 exlv2_tW exlv2_Ωf)))
    [exlv2_tcall; exlv2_tf1].
Definition exlv2_tmain : rtree TLabel :=
  RNode (MkTLabel (RLet exlv2_Ω1) (JExp (MkEJ exlv2_Θ exlv2_G0 exlv2_Ω0 exlv2_main exlv2_tW exlv2_Ωf)))
    [exlv2_ttags; exlv2_tlety].

Definition exlv2_Af : AEnv := {[Rf := Started (fam_const exlv2_DD Tree Lf)]}.
Definition exlv2_tbody : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ exlv2_Θ (MkTyCtx ∅ ∅ ∅) (MkAlCtx exlv2_Af Nf ∅) body_f (MkLTy Tree lfr)
    (MkAlCtx exlv2_Af ∅ {[lfr]})).
Definition exlv2_tfun : rtree TLabel := RNode (MkTLabel (RFunDef ∅) (JFun (MkFJ exlv2_Θ fd_f))) [exlv2_tbody].

Definition exlv2_P : Top := MkTop exlv2_DD FDf exlv2_main.
Definition exlv2_b : Boot := MkBoot exlv2_Rw exlv2_Lw exlv2_W.
Definition exlv2_tprog : rtree TLabel :=
  RNode (MkTLabel (RProgram exlv2_Rw exlv2_Lw) (JProg (MkPrJ exlv2_Θ exlv2_P exlv2_tW exlv2_Ωf)))
    [exlv2_tfun; exlv2_tmain].

(** *** Validity *)

Ltac exlv2_unf := unfold exlv2_G0, exlv2_Gt, exlv2_Gz, exlv2_G2, exlv2_G3, exlv2_G4, exlv2_G5, exlv2_Γ3, exlv2_Γ2,
  exlv2_Σ3, exlv2_Σ2, exlv2_C5, exlv2_C4, exlv2_Ct, exlv2_C0, exlv2_N0, exlv2_Nt, exlv2_N1, exlv2_N5, exlv2_N4,
  exlv2_Ne, exlv2_U2, exlv2_U1, exlv2_Uf in *.
Ltac exlv2_dsj H := repeat match type of H with _ ∨ _ => destruct H as [H|H] end.
Ltac exlv2_fresh_set := apply Fresh_locset_iff; intros ?x ?Hx; exlv2_unf; set_unfold in Hx;
  repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; try contradiction; subst; by_decide.
Ltac exlv2_fresh_tenv := apply Fresh_tenv_iff; intros ?x ?t ?Hx; exlv2_unf;
  repeat match type of Hx with
  | <[_ := _]> _ !! _ = Some _ => apply lookup_insert_Some in Hx as [[<- <-]|[_ Hx]]; [split; [intros [=]|by_decide]|]
  | ∅ !! _ = Some _ => by rewrite lookup_empty in Hx
  end.
Ltac exlv2_fresh_cenv := apply Fresh_cenv_iff; intros ?l ?le ?Hx; exlv2_unf; map_cases Hx; (split; by_decide).

Lemma exlv2_valid_var G Ω x t :
  tc_G G !! x = Some t → lty_loc t ∈ tc_S G → TyAt exlv2_DD exlv2_Θ (loc_pos (lty_loc t)) (lty_ty t) →
  TValid exlv2_DD FDf (leaf RVar (MkEJ exlv2_Θ G Ω (EVal (VVar x)) t Ω)).
Proof.
  intros H1 H2 H3. destruct G as [Γ Σ C]. apply adequacy_Var. split; [|done]. simpl. split_and!; try done; reflexivity.
Qed.

Lemma exlv2_desc_k1 : opt_rel AEnvEq (a_desc exlv2_DD exlv2_Θ exlv2_A1 exlv2_Rw [exlv2_κ1] exlv2_L1) (Some exlv2_A1).
Proof.
  apply (exlv2_desc _ _ exlv2_W); [reflexivity|apply exlv2_paths_W; tauto|]. intros q. unfold fam_desc, fam_point.
  destruct (decide (Desc exlv2_DD exlv2_W [exlv2_κ1] q)) as [Hd|Hd]; rewrite exlv2_desc_1 in Hd;
    [by rewrite decide_True|by rewrite decide_False].
Qed.

Lemma exlv2_desc_tags : opt_rel AEnvEq (a_desc exlv2_DD exlv2_Θ exlv2_A0 exlv2_Rw [exlv2_κ1] exlv2_L1) (Some exlv2_A1).
Proof.
  apply (exlv2_desc _ _ exlv2_W); [reflexivity|apply exlv2_paths_W; tauto|]. intros q. unfold fam_desc, fam_point.
  destruct (decide (Desc exlv2_DD exlv2_W [exlv2_κ1] q)) as [Hd|Hd]; rewrite exlv2_desc_1 in Hd;
    [by rewrite decide_True|by rewrite decide_False].
Qed.

Lemma exlv2_desc_succ : opt_rel AEnvEq (a_desc exlv2_DD exlv2_Θ exlv2_A1 exlv2_Rw [exlv2_κ1] exlv2_Lw) (Some exlv2_A0).
Proof.
  apply (exlv2_desc _ _ exlv2_W); [reflexivity|apply exlv2_paths_W; tauto|]. intros q. unfold fam_desc, fam_point.
  destruct (decide (Desc exlv2_DD exlv2_W [exlv2_κ1] q)) as [Hd|Hd]; rewrite exlv2_desc_1 in Hd.
  - subst q. unfold exlv2_f0, fam_const. rewrite decide_True; [done|]. apply exlv2_paths_W. tauto.
  - by rewrite decide_False.
Qed.

(** [Zero L₁^{ρ₁}] *)
Lemma exlv2_valid_tzero : TValid exlv2_DD FDf exlv2_tzero.
Proof.
  apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_Data. simpl. change (num_factored [] Nat) with 0. simpl. split_and!.
  - done.
  - by_decide.
  - tyat.
  - done.
  - done.
  - done.
  - intros jj H1 H2. lia.
  - intros H. lia.
  - intros k H1 H2. lia.
  - exlv2_unf. set_solver.
  - eapply notin_fieldlinks_other; [reflexivity|done].
  - intros jj a H1 H2. lia.
  - intros π' Lx Hp Hne. apply exlv2_paths_Nat in Hp. done.
  - intros H. lia.
  - intros _. exists exlv2_L1. split_and!; [done|obs|exlv2_unf; set_solver].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - exact exlv2_desc_k1.
  - intros x. exlv2_unf. split.
    + intros Hx. split_and!; [set_unfold in Hx; set_unfold; exlv2_dsj Hx; subst; tauto|intros ->; set_unfold in Hx; exlv2_dsj Hx; discriminate Hx|intros a Ha; by apply elem_of_nil in Ha|].
      intros (K' & j' & π' & Hp & _). apply exlv2_paths_Nat in Hp. done.
    + intros (Hx & Hne & _ & _). set_unfold in Hx. set_unfold.
      repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; subst; tauto.
  - intros x. split.
    + intros ->%elem_of_singleton. by right.
    + intros [(Hx & _ & _)| ->]; set_solver.
Qed.

(** [Succ L_w^{ρ₁} [z]] *)
Lemma exlv2_valid_tsucc : TValid exlv2_DD FDf exlv2_tsucc.
Proof.
  apply adequacy_Data. split_and!.
  - unfold Rule_Data. simpl. change (num_factored [Nat] Nat) with 0. simpl. split_and!.
    + done.
    + by_decide.
    + tyat.
    + done.
    + done.
    + done.
    + intros jj H1 H2. lia.
    + intros _. exists exlv2_L1, exlv2_Lw. split_and!; reflexivity.
    + intros k H1 H2. lia.
    + exlv2_unf. set_solver.
    + apply notin_fieldlinks_none. reflexivity.
    + intros jj a H1 H2. lia.
    + intros π' Lx Hp Hne. apply exlv2_paths_Nat in Hp. done.
    + intros _. exists exlv2_L1. split; [done|obs].
    + intros H. lia.
    + intros jj H1 H2. lia.
    + intros tt a Ha. destruct tt as [|tt]; simpl in Ha; [injection Ha as <-; set_solver|done].
    + exact exlv2_desc_succ.
    + intros x. exlv2_unf. split.
      * intros Hx. split_and!; [set_unfold in Hx; set_unfold; exlv2_dsj Hx; subst; tauto|intros ->; set_unfold in Hx; exlv2_dsj Hx; discriminate Hx|intros a Ha; by apply elem_of_nil in Ha|].
        intros (K' & j' & π' & Hp & _). apply exlv2_paths_Nat in Hp. done.
      * intros (Hx & Hne & _ & _). set_unfold in Hx. set_unfold.
        repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; subst; tauto.
    + intros x. exlv2_unf. split.
      * intros ->%elem_of_singleton. by right.
      * intros [(Hx & _ & Hn)| ->]; [|set_solver]. exfalso. apply elem_of_singleton in Hx as ->.
        by apply (Hn exlv2_L1); [left|].
  - done.
  - intros i v k Hv Hk. assert (Hm : num_factored [Nat] (lty_ty exlv2_t1) = 0) by reflexivity. rewrite Hm.
    destruct i as [|i]; simpl in Hv, Hk; simplify_eq.
    split_and!; [apply exlv2_valid_var; [reflexivity|cbn; set_solver|tyat]|intros ?; lia|].
    intros _. exists exlv2_L1. split; [done|]. eprem.
Qed.

Lemma exlv2_valid_tletz : TValid exlv2_DD FDf exlv2_tletz.
Proof.
  apply adequacy_Let. exists exlv2_tzero, exlv2_tsucc.
  split_and!; [done|apply exlv2_valid_tzero|apply exlv2_valid_tsucc|eprem|eprem].
Qed.

Lemma exlv2_fresh_L1 : FreshCtx (NAtom exlv2_L1) exlv2_G0 exlv2_Ω0.
Proof.
  unfold FreshCtx, exlv2_Ω0. cbn [tc_G tc_S tc_C ac_A ac_N ac_U exlv2_G0].
  split_and!; [exlv2_fresh_tenv|exlv2_fresh_set|exlv2_fresh_cenv|by apply AFresh_atom_const|exlv2_fresh_set|exlv2_fresh_set].
Qed.

Lemma exlv2_pathsat_1 κ π' : ¬ PathsAt exlv2_DD exlv2_Θ exlv2_ρ1 (κ :: π').
Proof.
  intros (τ & (τR & HR & Ht) & Hp). injection HR as <-.
  assert (τ = Nat) as ->. { apply (TypeAt_functional _ _ _ _ Ht). apply type_at_exact_spec. reflexivity. }
  apply exlv2_paths_Nat in Hp. done.
Qed.

Lemma exlv2_descat_1 q : DescAt exlv2_DD exlv2_Θ exlv2_ρ1 q ↔ q = [exlv2_κ1].
Proof.
  split.
  - intros (τR & HR & Hd). injection HR as <-. by apply exlv2_desc_1.
  - intros ->. exists exlv2_W. split; [done|]. by apply exlv2_desc_1.
Qed.

(** [letloc L₁^{ρ₁} = advanceTags(L_w^{ρ₁}, Succ)] *)
Lemma exlv2_valid_ttags : TValid exlv2_DD FDf exlv2_ttags.
Proof.
  apply adequacy_Tags. split.
  - unfold Rule_Tags. simpl. split_and!.
    + done.
    + obs.
    + exlv2_unf. set_solver.
    + exists Nat. change (num_factored [Nat] Nat) with 0. split_and!; [tyat|by_decide|simpl; lia|].
      by apply FieldChain_one.
    + apply CR_base. apply notin_fieldlinks_none. reflexivity.
    + intros κ π' Lx Hp. exfalso. by apply exlv2_pathsat_1 in Hp.
    + apply exlv2_fresh_L1.
    + exlv2_unf. set_solver.
    + done.
  - exists exlv2_tletz. split_and!; [done|apply exlv2_valid_tletz|]. simpl. split_and!; try done.
    + exact exlv2_desc_tags.
    + intros x. exlv2_unf. split.
      * intros Hx. split.
        -- set_unfold in Hx. repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; subst;
             first [by left; set_solver|by right; exists [exlv2_κ1]; split; [apply exlv2_descat_1|]].
        -- intros (κ & π' & Hp & _). by apply exlv2_pathsat_1 in Hp.
      * intros [[Hx|(q & Hq%exlv2_descat_1 & ->)] _]; [set_solver|]. subst q. set_solver.
Qed.

(** [f [L_w^{ρ₂}] ()] *)
Lemma exlv2_valid_tcall : TValid exlv2_DD FDf exlv2_tcall.
Proof.
  apply adequacy_App. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_App. simpl. split_and!.
  - apply FunctionLookup_f.
  - split_and!; [done|intros i a Ha; done|]. exists (Lf, Rf). split; done.
  - done.
  - done.
  - intros [|i] [|k] qi qk li lk Hi Hk Hli Hlk _; simpl in *; simplify_eq; done.
  - done.
  - done.
  - tyat.
  - by_decide.
  - apply notin_fieldlinks_none. reflexivity.
  - obs.
  - intros πc Hp Hne. apply exlv2_paths_Tree in Hp as [->| ->]; [done|]. split_and!.
    + apply notin_fieldlinks_none. reflexivity.
    + intros (l1 & le & Hl1 & Hs). unfold exlv2_C0 in Hl1. apply lookup_singleton_Some in Hl1 as [_ <-]. done.
    + intros Lx Hin. exlv2_unf. set_unfold in Hin. exlv2_dsj Hin; simpl in Hin; simplify_eq Hin; done.
  - reflexivity.
  - intros x. exlv2_unf. split.
    + intros Hx. set_unfold in Hx. subst x. split; [by_decide|]. intros (π'' & _ & Heq). destruct π''; simplify_eq Heq.
    + intros (Hx & Hn). set_unfold in Hx. set_unfold. exlv2_dsj Hx; subst x; [done| |]; exfalso; apply Hn.
      * exists []. split; [apply exlv2_paths_Tree; by left|reflexivity].
      * exists [κN1]. split; [apply exlv2_paths_Tree; by right|reflexivity].
  - done.
Qed.

Lemma exlv2_fresh_w1 : FreshCtx (NAtom exlv2_w1) exlv2_G3 exlv2_Ω2.
Proof.
  unfold FreshCtx, exlv2_Ω2. cbn [tc_G tc_S tc_C ac_A ac_N ac_U exlv2_G3].
  split_and!; [exlv2_fresh_tenv|exlv2_fresh_set|exlv2_fresh_cenv|unfold exlv2_A0, exlv2_f0; by apply AFresh_atom_const
    |exlv2_fresh_set|exlv2_fresh_set].
Qed.

Lemma exlv2_fresh_w2 : FreshCtx (NAtom exlv2_w2) exlv2_G4 exlv2_Ω4.
Proof.
  unfold FreshCtx, exlv2_Ω4. cbn [tc_G tc_S tc_C ac_A ac_N ac_U exlv2_G4].
  split_and!; [exlv2_fresh_tenv|exlv2_fresh_set|exlv2_fresh_cenv| |exlv2_fresh_set|exlv2_fresh_set].
  apply AFresh_atom. intros R f π L' HA Hf. unfold exlv2_A4 in HA. apply lookup_singleton_Some in HA as [<- [= <-]].
  unfold fam_point in Hf. destruct (decide (π = [])); [by injection Hf as <-|].
  unfold exlv2_f0 in Hf. by apply fam_const_Some in Hf as [-> _].
Qed.

Lemma exlv2_valid_vx : TValid exlv2_DD FDf exlv2_tvx.
Proof. apply exlv2_valid_var; [reflexivity|cbn; set_solver|tyat]. Qed.

Lemma exlv2_valid_vy : TValid exlv2_DD FDf exlv2_tvy.
Proof. apply exlv2_valid_var; [reflexivity|cbn; set_solver|tyat]. Qed.

(** [MkW L_w^{R_w} [x; y]] *)
Lemma exlv2_valid_tmkw : TValid exlv2_DD FDf exlv2_tmkw.
Proof.
  apply adequacy_Data. split_and!.
  - unfold Rule_Data. simpl. change (num_factored [Nat; Tree] exlv2_W) with 2. simpl. split_and!.
    + done.
    + by_decide.
    + tyat.
    + done.
    + done.
    + done.
    + intros jj H1 H2. destruct jj as [|[|[|jj]]]; try lia; [exists exlv2_w1, exlv2_Lw, Nat|exists exlv2_w2, exlv2_w1, Tree];
        split_and!; reflexivity.
    + intros H. lia.
    + intros k H1 H2. lia.
    + by_decide.
    + eapply notin_fieldlinks_other; [reflexivity|done].
    + intros jj a H1 H2 Ha. destruct jj as [|[|[|jj]]]; try lia; injection Ha as <-; by_decide.
    + intros π' Lx Hp Hne Hin. exfalso. revert Hin. simpl. apply root_set_no_descendant; [|done].
      intros x Hx. exlv2_unf. set_unfold in Hx. exlv2_dsj Hx; subst x; reflexivity.
    + intros H. lia.
    + intros _. exists exlv2_w2. split_and!; [done|obs|by_decide].
    + intros jj H1 H2. destruct jj as [|[|[|jj]]]; try lia; by_decide.
    + intros tt a Ha. done.
    + unfold exlv2_A5, exlv2_A0, exlv2_f0. apply desc_root_singleton; [reflexivity|]. intros π L' Hf.
      unfold fam_point in Hf. destruct (decide (π = [])) as [->|]; [apply exlv2_paths_W; by left|].
      destruct (decide (π = [])) as [->|]; [apply exlv2_paths_W; by left|]. by apply const_support in Hf.
    + intros x. split; [intros Hx; set_unfold in Hx; done|]. intros (Hx & Hne & Hn & _). exfalso. exlv2_unf.
      set_unfold in Hx. exlv2_dsj Hx; subst x; [done|apply (Hn exlv2_w1); [left|done]|apply (Hn exlv2_w2); [right; left|done]].
    + intros x. split.
      * intros Hx. exlv2_unf. set_unfold in Hx. subst x. by right.
      * intros [(Hx & Hj & _)| ->]; [|exlv2_unf; set_unfold; done]. exfalso. exlv2_unf. set_unfold in Hx.
        exlv2_dsj Hx; subst x; [exact (Hj 1 ltac:(lia) ltac:(lia) eq_refl)|exact (Hj 2 ltac:(lia) ltac:(lia) eq_refl)].
  - done.
  - intros i v k Hv Hk. assert (Hm : num_factored [Nat; Tree] (lty_ty exlv2_tW) = 2) by reflexivity. rewrite Hm.
    destruct i as [|[|i]]; simpl in Hv, Hk; simplify_eq.
    + split_and!; [apply exlv2_valid_vx| |intros ?; lia]. intros _. exists Nat. split; [done|]. eprem.
    + split_and!; [apply exlv2_valid_vy| |intros ?; lia]. intros _. exists Tree. split; [done|]. eprem.
Qed.

(** [letloc w₂^{R_w} = advanceField(w₁^{R_w}, MkW, 2, Tree@L_w^{ρ₂})] *)
Lemma exlv2_valid_tf2 : TValid exlv2_DD FDf exlv2_tf2.
Proof.
  apply adequacy_Field. split.
  - unfold Rule_Field. simpl. split_and!.
    + done.
    + done.
    + obs.
    + by_decide.
    + by_decide.
    + by_decide.
    + apply exlv2_tof_2.
    + split_and!; [lia|done|]. exists [exlv2_Lw; exlv2_w1]. split_and!; [done|done|done|].
      intros k H1 H2. assert (k = 1) as -> by lia. exists exlv2_w1, exlv2_Lw, Nat.
      split_and!; [done|done|apply exlv2_tof_1|reflexivity].
    + apply exlv2_fresh_w2.
    + by_decide.
    + done.
  - exists exlv2_tmkw. split_and!; [done|apply exlv2_valid_tmkw|]. simpl. split_and!; try done.
    all: unfold exlv2_A4, exlv2_A5; apply (point_singleton _ _ _ exlv2_W); [reflexivity|apply exlv2_paths_W; by left].
Qed.

(** [letloc w₁^{R_w} = advanceField(L_w^{R_w}, MkW, 1, Nat@L_w^{ρ₁})] *)
Lemma exlv2_valid_tf1 : TValid exlv2_DD FDf exlv2_tf1.
Proof.
  apply adequacy_Field. split.
  - unfold Rule_Field. simpl. split_and!.
    + done.
    + done.
    + obs.
    + by_decide.
    + by_decide.
    + by_decide.
    + apply exlv2_tof_1.
    + by apply FieldChain_one.
    + apply exlv2_fresh_w1.
    + by_decide.
    + done.
  - exists exlv2_tf2. split_and!; [done|apply exlv2_valid_tf2|]. simpl. split_and!; try done.
    all: unfold exlv2_A0, exlv2_A4; apply (point_singleton _ _ _ exlv2_W); [reflexivity|apply exlv2_paths_W; by left].
Qed.

Lemma exlv2_valid_tlety : TValid exlv2_DD FDf exlv2_tlety.
Proof.
  apply adequacy_Let. exists exlv2_tcall, exlv2_tf1.
  split_and!; [done|apply exlv2_valid_tcall|apply exlv2_valid_tf1|eprem|eprem].
Qed.

Lemma exlv2_valid_tmain : TValid exlv2_DD FDf exlv2_tmain.
Proof.
  apply adequacy_Let. exists exlv2_ttags, exlv2_tlety.
  split_and!; [done|apply exlv2_valid_ttags|apply exlv2_valid_tlety|eprem|eprem].
Qed.

(** *** The function at [Θ_w], the program, admission *)

Lemma exlv2_Θ_Rf : exlv2_Θ !! Rf = Some Tree.
Proof. reflexivity. Qed.

Lemma exlv2_Θ_Rw : exlv2_Θ !! exlv2_Rw = Some exlv2_W.
Proof. reflexivity. Qed.

Lemma exlv2_Nf_iff x : x ∈ Nf ↔ ∃ π, PathsReg exlv2_DD exlv2_Θ Rf π ∧ x = MkLoc Lf (MkPos Rf π).
Proof.
  unfold Nf, PathsReg. rewrite exlv2_Θ_Rf. split.
  - intros Hx. set_unfold in Hx. destruct Hx as [->| ->]; [exists []|exists [κN1]];
      (split; [|done]); exists Tree; (split; [done|]); apply exlv2_paths_Tree; by (left + right).
  - intros (π & (τR & [= <-] & Hp%exlv2_paths_Tree) & ->). destruct Hp as [->| ->]; by_decide.
Qed.

Lemma exlv2_valid_tbody : TValid exlv2_DD FDf exlv2_tbody.
Proof.
  apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_Data. simpl. change (num_factored [] Tree) with 0. simpl. split_and!.
  - done.
  - by_decide.
  - tyat.
  - done.
  - done.
  - done.
  - intros jj H1 H2. lia.
  - intros H. lia.
  - intros k H1 H2. lia.
  - by_decide.
  - by apply notin_fieldlinks_none.
  - intros jj a H1 H2. lia.
  - intros π' Lx Hp Hne Hin. apply exlv2_paths_Tree in Hp as [->| ->]; [done|]. simpl in Hin.
    unfold Nf in Hin. set_unfold in Hin. destruct Hin as [[=]|[= ->]].
    split; [done|]. by exists Node, 1, [].
  - intros H. lia.
  - intros _. exists Lf. split_and!; [done|obs|by_decide].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - unfold exlv2_Af. apply desc_root_singleton; [reflexivity|apply const_support].
  - intros x. split; [intros Hx; set_unfold in Hx; done|].
    intros (Hx & Hne & _ & Hn). unfold Nf in Hx. set_unfold in Hx. destruct Hx as [->| ->]; [done|].
    exfalso. apply Hn. exists Node, 1, []. split_and!; [apply exlv2_paths_Tree; by right|done|done].
  - intros x. split.
    + intros ->%elem_of_singleton. by right.
    + intros [(Hx & _ & _)| ->]; [set_unfold in Hx; done|by_decide].
Qed.

Lemma exlv2_valid_tfun : TValid exlv2_DD FDf exlv2_tfun.
Proof.
  apply adequacy_FunDef. split.
  - unfold Rule_FunDef. simpl. split_and!.
    + split_and!; [done| |].
      * intros i a Ha. done.
      * exists (Lf, Rf). split; done.
    + done.
    + apply NoDup_singleton.
    + constructor.
    + by exists Tree.
    + set_solver.
  - exists exlv2_tbody. split_and!; [done|apply exlv2_valid_tbody|]. simpl. split_and!; try done.
    + exists Tree. split; done.
    + intros x. apply exlv2_Nf_iff.
    + exists Tree. split; done.
Qed.

Lemma exlv2_seed : SeedSet exlv2_DD exlv2_Θ exlv2_Rw exlv2_Lw exlv2_N0.
Proof.
  intros x. unfold exlv2_N0, PathsReg. rewrite exlv2_Θ_Rw. split.
  - intros Hx. set_unfold in Hx. exlv2_dsj Hx; subst x;
      [exists []|exists [exlv2_κ1]|exists [exlv2_κ2]|exists [exlv2_κ2; κN1]]; (split; [|done]); exists exlv2_W;
      (split; [done|]); apply exlv2_paths_W; tauto.
  - intros (π & (τR & [= <-] & Hp) & ->). apply exlv2_paths_W in Hp. exlv2_dsj Hp; subst π; by_decide.
Qed.

Lemma exlv2_valid_tprog : TValid exlv2_DD FDf exlv2_tprog.
Proof.
  apply adequacy_Program. split_and!.
  - unfold Rule_Program. simpl. split_and!.
    + done.
    + done.
    + apply exlv2_DD_wf.
    + apply NoDup_singleton.
    + repeat constructor.
    + reflexivity.
    + by exists exlv2_W.
    + set_solver.
    + intros x Hx. unfold exlv2_Uf in Hx. by apply elem_of_singleton in Hx as ->.
  - done.
  - intros [|i] fd k Hfd Hk; simpl in *; simplify_eq; try done. split; [apply exlv2_valid_tfun|done].
  - exists exlv2_tmain. split_and!; [done|apply exlv2_valid_tmain|]. simpl. split_and!; try done.
    + exists exlv2_W. split; [done|reflexivity].
    + exists exlv2_W. split; [done|reflexivity].
    + exact exlv2_seed.
Qed.

Theorem exlv2_admitted : AdmittedWith exlv2_P exlv2_b exlv2_Θ exlv2_tprog exlv2_tW exlv2_Ωf.
Proof.
  refine (conj _ (conj _ (conj _ (conj _ _)))).
  - apply Consistent_iff. by_decide.
  - by_decide.
  - by_decide.
  - reflexivity.
  - split; [exact exlv2_valid_tprog|reflexivity].
Qed.

(** The initial configuration's witness is [exlv2_tmain] itself, at its own inputs ([lem_initial_cfgwf_at]). *)
Lemma exlv2_cfg :
  CfgWFAt exlv2_DD FDf exlv2_b exlv2_Θ [] (init_menv exlv2_DD exlv2_b) exlv2_main exlv2_W exlv2_tmain exlv2_G0
    exlv2_Ω0 exlv2_l0 exlv2_Ωf.
Proof.
  destruct (lem_initial_cfgwf_at _ _ _ _ _ _ exlv2_admitted) as (ks & k & A0 & N0 & Oc & Ht & Hk & Hw & _).
  unfold exlv2_tprog in Ht. injection Ht as <-. simpl in Hk. injection Hk as <-.
  pose proof Hw as (_ & _ & Hc & _). unfold exlv2_tmain, exlv2_Ω0 in Hc. cbn in Hc. simplify_eq Hc. intros; subst. exact Hw.
Qed.

(** The general rooted contract at the actual T-Let [exlv2_tmain]: [E_out = □], [D_step = D_root = D₀],
    [Q = ∅], [p = ε], against the root's output pending and consumable sets ([exle_hole_hyps]). *)
Theorem exlv2_hyps :
  PresHyps exlv2_DD FDf exlv2_b exlv2_Θ [] (init_menv exlv2_DD exlv2_b) CHole exlv2_tmain exlv2_tmain exlv2_tmain ∅ []
    exlv2_G0 exlv2_Ω0 exlv2_main exlv2_tW exlv2_Ωf ∅ exlv2_Uf.
Proof. exact (exle_hole_hyps _ _ _ _ _ _ _ _ _ _ _ _ _ exlv2_cfg). Qed.

(** ** The first step: D-LetLoc-Advance-Tags at the initial configuration

    [M₀ = {L_w^{R_w} ↦ zeroCursor(W)}]; the redex resolves [L_w^{ρ₁}] to
    [c = zeroCursor(W)↓(MkW,1) = zeroCursor(Nat)], picks [L_F] and adds
    [L_F^{ρ₁} ↦ tagNext(c)]. *)

Definition exlv2_M0 : MEnv := init_menv exlv2_DD exlv2_b.
Definition exlv2_c : cursor := zero_cursor exlv2_DD Nat.
Definition exlv2_M' : MEnv := <[exlv2_kF := tag_next exlv2_c]> exlv2_M0.
Definition exlv2_r' : Expr := atom_rename exlv2_L1 exlv2_LF exlv2_e0.
Definition exlv2_E : Ctx := ctx_comp CHole (CLet exlv2_x exlv2_t1 CHole exlv2_e2).
Definition exlv2_C1 : CEnv := <[exlv2_kF := LAdvTags exlv2_l1 Succ]> exlv2_C0.
Definition exlv2_sd : StepData := lt_sd exlv2_L1 exlv2_LF exlv2_Lw exlv2_ρ1 Succ.
Definition exlv2_Q' : gset Region := le_Q (ac_A exlv2_Ω0) exlv2_r exlv2_e2.

Lemma exlv2_infac_1 : InFac exlv2_DD exlv2_W exlv2_κ1.
Proof. exists [Nat; Tree], Nat. split_and!; [by_decide|simpl; lia|reflexivity|done]. Qed.

Lemma exlv2_proj : proj (zero_cursor exlv2_DD exlv2_W) [exlv2_κ1] = Some exlv2_c.
Proof.
  cbn [proj]. destruct (zero_cursor_eqn (DD := exlv2_DD) exlv2_W exlv2_DD_wf) as [_ Hs].
  rewrite (proj2 (Hs exlv2_κ1 exlv2_c) (ex_intro _ Nat (conj exlv2_infac_1 (conj exlv2_tof_1 eq_refl)))).
  reflexivity.
Qed.

Lemma exlv2_mres : MRes exlv2_DD exlv2_Θ exlv2_M0 exlv2_l1 exlv2_c.
Proof.
  exists [], [exlv2_κ1], exlv2_W, exlv2_W, (zero_cursor exlv2_DD exlv2_W).
  split_and!; [reflexivity|reflexivity|reflexivity|constructor|apply exlv2_paths_W; tauto|exact exlv2_proj].
Qed.

Lemma exlv2_M0_kF : exlv2_M0 !! exlv2_kF = None.
Proof. reflexivity. Qed.

Lemma exlv2_fresh_M a : a ∈ menv_names exlv2_M0 → a = NAtom exlv2_Lw ∨ a = NRegion exlv2_Rw.
Proof.
  intros (l & c & Hl & Ha)%elem_of_menv_names. unfold exlv2_M0, init_menv in Hl.
  apply lookup_singleton_Some in Hl as [<- _]. cbn in Ha. set_unfold in Ha. tauto.
Qed.

Lemma exlv2_fresh : FreshForTransition exlv2_Θ [] exlv2_M0 exlv2_E exlv2_r FDf (NAtom exlv2_LF).
Proof.
  split; [|by intros R [=]]. unfold Fresh, transition_names. rewrite !elem_of_app.
  intros [H|[H|[H|H]]]; [revert H; by_decide|by apply exlv2_fresh_M in H as [?|?]|revert H; by_decide|revert H; by_decide].
Qed.

Lemma exlv2_step : BasicStep exlv2_DD FDf exlv2_Θ [] exlv2_M0 exlv2_E exlv2_r exlv2_Θ [] exlv2_M' exlv2_r'.
Proof. unfold exlv2_r, exlv2_M', exlv2_r'. apply D_Tags; [exact exlv2_mres|exact exlv2_fresh]. Qed.

Lemma exlv2_tags_of : TagsStepOf exlv2_M0 exlv2_M' exlv2_r exlv2_r' exlv2_sd.
Proof. exists exlv2_L1, exlv2_ρ1, exlv2_Lw, Succ, exlv2_e0, exlv2_LF, exlv2_c. split_and!; reflexivity. Qed.

Lemma exlv2_meta : StepMeta exlv2_DD FDf exlv2_Θ [] exlv2_M0 exlv2_E exlv2_r exlv2_Θ [] exlv2_M' exlv2_r' exlv2_sd.
Proof. split; [exact exlv2_step|]. right; right; right; left. exact exlv2_tags_of. Qed.

Lemma exlv2_ren : StepRenOf FDf exlv2_Θ [] exlv2_M0 exlv2_E exlv2_r exlv2_Θ exlv2_M' exlv2_r' (SR_atom exlv2_L1 exlv2_LF).
Proof.
  split; [done|]. exists exlv2_ρ1, (LAdvTags exlv2_l1 Succ), exlv2_e0, (tag_next exlv2_c).
  split_and!; [reflexivity|reflexivity|reflexivity|exact exlv2_fresh].
Qed.

(** One link deeper ([le_inner_hyps]): the contract at the restricted first premise. *)
Lemma exlv2_inner_hyps :
  PresHyps exlv2_DD FDf exlv2_b exlv2_Θ [] exlv2_M0 exlv2_E (rs_tree exlv2_Q' exlv2_ttags) exlv2_tmain exlv2_ttags
    (∅ ∪ exlv2_Q') [0] exlv2_G0 (rs_al exlv2_Q' exlv2_Ω0) exlv2_r exlv2_t1 (rs_al exlv2_Q' exlv2_Ω1) ∅ exlv2_Uf.
Proof.
  destruct (le_inner_hyps exlv2_hyps) as (mid & k0 & k1 & A0 & O0 & D01 & HD & Hc0 & _ & _ & _ & Hsub & _ & _ & Hph).
  unfold exlv2_tmain in HD. injection HD; intros; subst mid k0 k1.
  unfold exlv2_ttags in Hc0. cbn in Hc0. injection Hc0; intros; subst A0 O0.
  cbn in Hsub. injection Hsub as <-. exact Hph.
Qed.

Lemma exlv2_tgt_empty (a : Atom) x : x ∈ (∅ : LocSet) → loc_atom x ≠ a.
Proof. intros Hx. by apply elem_of_empty in Hx. Qed.

(** The inner package: [lem_preservation_lt] at the inner contract and the actual step. *)
Lemma exlv2_pkg :
  ∃ N'' A'' A''' D'',
    ReductPackageAt exlv2_DD FDf exlv2_b (rs_tree exlv2_Q' exlv2_ttags)
      (MkEJ exlv2_Θ exlv2_G0 (rs_al exlv2_Q' exlv2_Ω0) exlv2_r exlv2_t1 (rs_al exlv2_Q' exlv2_Ω1)) ∅ exlv2_Uf [] exlv2_M0
      exlv2_Θ [] exlv2_M' exlv2_r' exlv2_E CHole exlv2_sd ∅ exlv2_C1 A'' N'' ∅ A''' ∅ D''.
Proof.
  destruct (lem_preservation_lt exlv2_DD FDf exlv2_b exlv2_Θ [] exlv2_M0 exlv2_E _ _ _ _ _ exlv2_G0 _ exlv2_L1 exlv2_Lw
    exlv2_ρ1 Succ exlv2_e0 exlv2_t1 _ ∅ exlv2_Uf exlv2_Θ [] exlv2_M' exlv2_r' exlv2_inner_hyps exlv2_step
    (λ x Hx, exlv2_tgt_empty _ x Hx) (λ Lf c _ _ x Hx, exlv2_tgt_empty _ x Hx))
    as (Lf & c & L0 & N'' & A'' & A''' & D'' & _ & _ & _ & _ & HM & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hpkg).
  unfold exlv2_M' in HM.
  destruct (SoCal.Examples.PreservationLT.pick_unique exlv2_M0 exlv2_ρ1 Lf exlv2_LF (tag_next c) (tag_next exlv2_c) exlv2_M0_kF HM)
    as [-> _].
  exists N'', A'', A''', D''. exact Hpkg.
Qed.

(** ** D_root's data at the program *)

Lemma exlv2_cc_tmain : ClauseComplete exlv2_tmain.
Proof.
  intros p lab n Hl Hn. assert (H : AllNodes (λ lab, case_clauses lab = None) exlv2_tmain)
    by (unfold exlv2_tmain, exlv2_ttags, exlv2_tletz, exlv2_tzero, exlv2_tsucc, exlv2_tvz, exlv2_tlety, exlv2_tcall,
          exlv2_tf1, exlv2_tf2, exlv2_tmkw, exlv2_tvx, exlv2_tvy, leaf;
        repeat match goal with
        | |- AllNodes _ (RNode _ _) => apply AllNodes_node; split; [reflexivity|]
        | |- Forall _ _ => constructor
        end).
  by rewrite (H p lab Hl) in Hn.
Qed.

Lemma exlv2_sc : ScopeDisc exlv2_main.
Proof. exact (SinglyBound_ScopeDisc_main _ _ _ _ (proj1 (proj2 (proj2 exlv2_admitted)))). Qed.

Lemma exlv2_rout : ∀ y, y ∈ ac_U exlv2_Ωf → pos_path (loc_pos y) = [].
Proof. intros y Hy. unfold exlv2_Ωf, exlv2_Uf in Hy. cbn in Hy. by apply elem_of_singleton in Hy as ->. Qed.

Lemma exlv2_HK :
  label_at exlv2_tmain (1 :: [0]) = Some (MkTLabel (RApp ts_f [] body_f)
    (JExp (MkEJ exlv2_Θ exlv2_G2 exlv2_Ω1 (EApp vf [exlv2_l2] []) (MkLTy Tree exlv2_l2) exlv2_Ω2))).
Proof. reflexivity. Qed.

Lemma exlv2_HP : PathOf exlv2_DD Tree [κN1].
Proof. apply exlv2_paths_Tree. by right. Qed.

(** ** Item 1: the production predicate on the actual continuation (complete application of [le_tapp_nopred]) *)

Theorem exlv2_tapp_nopred : TAppNoPred exlv2_DD exlv2_C1 exlv2_C0 exlv2_tlety.
Proof.
  destruct exlv2_pkg as (N'' & A'' & A''' & D'' & Hpkg).
  exact (le_tapp_nopred exlv2_b exlv2_Θ [] exlv2_M0 CHole exlv2_tmain exlv2_tmain exlv2_tmain ∅ [] ∅ ∅ exlv2_C0 exlv2_Ω0
    exlv2_x exlv2_t1 CHole exlv2_r exlv2_e2 exlv2_tW exlv2_Ωf ∅ exlv2_Uf exlv2_Θ [] exlv2_M' exlv2_r' exlv2_sd exlv2_Q'
    exlv2_ttags exlv2_Ω0 exlv2_Ω1 exlv2_r' ∅ exlv2_C1 A'' N'' ∅ A''' ∅ D'' exlv2_hyps exlv2_meta eq_refl eq_refl Hpkg
    exlv2_tlety eq_refl).
Qed.

Example exlv2_tapp_read :
  (* C really grows, by the step's own advancing entry, whose predecessor is on the call's output atom *)
  exlv2_C0 !! exlv2_kF = None ∧ exlv2_C1 !! exlv2_kF = Some (LAdvTags exlv2_l1 Succ) ∧
  (∀ k' le, exlv2_C1 !! k' = Some le → exlv2_C0 !! k' = None → k' = exlv2_kF ∧ le = LAdvTags exlv2_l1 Succ) ∧
  le_source (LAdvTags exlv2_l1 Succ) = Some exlv2_l1 ∧ loc_atom exlv2_l1 = loc_atom exlv2_l2 ∧
  (* the continuation's T-App, its output type [Tree] with the non-empty path [(Node,1)] *)
  subtree_at exlv2_tmain [1] = Some exlv2_tlety ∧
  label_at exlv2_tlety [0] = Some (MkTLabel (RApp ts_f [] body_f)
    (JExp (MkEJ exlv2_Θ exlv2_G2 exlv2_Ω1 exlv2_call (MkLTy Tree exlv2_l2) exlv2_Ω2))) ∧
  PathOf exlv2_DD Tree [κN1] ∧
  (* the predicate read there *)
  NoPred exlv2_C1 exlv2_C0 (MkLoc exlv2_Lw (pos_extend exlv2_ρ2 [κN1])).
Proof.
  split_and!; try reflexivity.
  - intros k' le H1 H2. unfold exlv2_C1 in H1. apply lookup_insert_Some in H1 as [[<- <-]|[_ H1]]; [done|]. congruence.
  - exact exlv2_HP.
  - exact (exlv2_tapp_nopred [0] _ eq_refl [κN1] exlv2_HP ltac:(discriminate)).
Qed.

(** ** Item 2 (at FD ≠ ∅): [le_carry_rooted] at the actual T-Let, no value restriction supplied *)

Theorem exlv2_carry :
  sd_ren exlv2_sd = sr_ren (SR_atom exlv2_L1 exlv2_LF) ∧
  (∀ l le, exlv2_C1 !! l = Some le → exlv2_C0 !! l = None →
     ∃ L e c, exlv2_r = ELetLoc (MkLoc L (loc_pos l)) le e ∧ exlv2_M0 !! l = None ∧ exlv2_M' = <[l := c]> exlv2_M0 ∧
       loc_atom l ∈ sd_atoms exlv2_sd) ∧
  let D2w := wk_tree (MkWk ∅ (∅ ∪ {[exlv2_l1]}) exlv2_C1 ∅) (sr_tree (SR_atom exlv2_L1 exlv2_LF) exlv2_Θ exlv2_tlety) in
  TValid exlv2_DD FDf D2w ∧ ClauseComplete D2w ∧
  tconcl D2w = JExp (MkEJ exlv2_Θ (MkTyCtx (<[exlv2_x := exlv2_t1]> ∅) (∅ ∪ {[exlv2_l1]}) exlv2_C1)
    (sr_alctx (SR_atom exlv2_L1 exlv2_LF) exlv2_Ω1) exlv2_e2 (sr_lty (SR_atom exlv2_L1 exlv2_LF) exlv2_tW)
    (sr_alctx (SR_atom exlv2_L1 exlv2_LF) exlv2_Ωf)) ∧
  (∀ p, IsNode D2w p ↔ IsNode exlv2_tlety p).
Proof.
  destruct exlv2_pkg as (N'' & A'' & A''' & D'' & Hpkg).
  destruct (le_carry_rooted exlv2_b exlv2_Θ [] exlv2_M0 CHole exlv2_tmain exlv2_tmain exlv2_tmain ∅ [] ∅ ∅ exlv2_C0
    exlv2_Ω0 exlv2_x exlv2_t1 CHole exlv2_r exlv2_e2 exlv2_tW exlv2_Ωf ∅ exlv2_Uf exlv2_Θ [] exlv2_M' exlv2_r' exlv2_sd
    exlv2_Q' exlv2_ttags exlv2_Ω0 exlv2_Ω1 exlv2_r' ∅ exlv2_C1 A'' N'' ∅ A''' ∅ D'' exlv2_hyps exlv2_meta eq_refl eq_refl
    Hpkg) as (k & mid & D1' & D2 & Ωin' & O1' & Ω1 & Ωo2 & Hk & Hren & Hbound & HD & Hc1 & Hc2 & HΩin & HΩ1 & HΩo2 & Hrest).
  pose proof (step_ren_unique _ _ _ _ _ _ _ _ _ _ _ Hk exlv2_ren) as ->.
  unfold exlv2_tmain in HD. injection HD; intros; subst mid D1' D2.
  unfold exlv2_tlety in Hc2. cbn [tconcl rlabel lconcl] in Hc2. injection Hc2; intros; subst Ω1 Ωo2.
  fold exlv2_tlety in Hrest.
  destruct Hrest as (Hv & Hcc & Hc & _ & _ & _ & _ & Hn).
  exact (conj Hren (conj Hbound (conj Hv (conj Hcc (conj Hc Hn))))).
Qed.

(** ** Items 4–5: [le_value_root] and the D_root readings at the actual Tags step *)

Theorem exlv2_value : le_source (LAdvTags exlv2_l1 Succ) ≠ Some (MkLoc exlv2_Lw (pos_extend exlv2_ρ2 [κN1])).
Proof.
  exact (le_value_root (E' := CHole) (r := exlv2_r) exlv2_hyps exlv2_L1 exlv2_ρ1 (LAdvTags exlv2_l1 Succ) exlv2_e0
    eq_refl [0] ts_f [] body_f exlv2_Θ exlv2_G2 exlv2_Ω1 vf [exlv2_l2] [] (MkLTy Tree exlv2_l2) exlv2_Ω2 exlv2_HK
    [κN1] exlv2_HP ltac:(discriminate)).
Qed.

Theorem exlv2_root :
  (∃ ΩK0 ΩK0', label_at exlv2_tmain [1; 0] = Some (MkTLabel (RApp ts_f [] body_f)
       (JExp (MkEJ exlv2_Θ exlv2_G2 ΩK0 (EApp vf [exlv2_l2] []) (MkLTy Tree exlv2_l2) ΩK0'))) ∧
     AlCtxEq exlv2_Ω1 (rs_al ∅ ΩK0) ∧ AlCtxEq exlv2_Ω2 (rs_al ∅ ΩK0')) ∧
  AppAt exlv2_tmain [1; 0] exlv2_l2 ∧ HasBnd exlv2_tmain [1; 0] ∧
  subtree_at exlv2_tmain [0] = Some exlv2_ttags ∧ ctx_addr CHole = [] ∧
  (∃ kR, subtree_at exlv2_tmain ([] ++ 0 :: ctx_addr CHole) = Some kR ∧ tconcl kR = tconcl exlv2_ttags) ∧
  (∀ bb, BndIn exlv2_tmain bb → [0] `prefix_of` b_addr bb → Flow exlv2_tmain bb (MkBnd [1; 0] SIn)) ∧
  FreeAtom exlv2_tmain exlv2_Lw.
Proof.
  destruct (le_call_root (E' := CHole) (r := exlv2_r) exlv2_hyps [0] _ _ _ _ _ _ _ _ _ _ _ exlv2_HK)
    as (ΩK0 & ΩK0' & Hl & H1 & H2 & Happ & Hb).
  destruct (le_redex_root (E' := CHole) (r := exlv2_r) exlv2_hyps) as (kR & ΩR & τR & ΩR' & Hs & _ & Hc & _).
  pose proof (le_first_before_second (E' := CHole) (r := exlv2_r) exlv2_hyps [0] Hb) as Hord.
  pose proof (le_out_free (E' := CHole) (r := exlv2_r) exlv2_hyps [0] exlv2_L1 exlv2_ρ1 (LAdvTags exlv2_l1 Succ) exlv2_e0
    exlv2_l2 exlv2_ρ1 eq_refl eq_refl Happ) as Hfree.
  split_and!; [by exists ΩK0, ΩK0'|exact Happ|exact Hb|reflexivity|reflexivity| |exact Hord|exact Hfree].
  exists kR. split; [exact Hs|]. cbn in Hs. injection Hs as <-. reflexivity.
Qed.

(** ** Item 3: the Tags and Field sites on the same actual tree *)

Lemma exlv2_dest_succ : DestAt (DD := exlv2_DD) exlv2_tmain [0; 0; 1] exlv2_l1.
Proof.
  exists [Nat], [], [exlv2_L1], exlv2_Θ, (<[exlv2_z := MkLTy Nat exlv2_k1]> ∅), (∅ ∪ {[exlv2_k1]}), exlv2_Ct, exlv2_A1,
    exlv2_N0, {[exlv2_k1]}, Succ, [VVar exlv2_z], exlv2_t1, exlv2_A0, exlv2_N1, exlv2_U1.
  split; [reflexivity|]. pose proof exlv2_valid_tsucc as Hv. apply adequacy_Data in Hv as (Hr & _). exact Hr.
Qed.

Lemma exlv2_dest_mkw : DestAt (DD := exlv2_DD) exlv2_tmain [1; 1; 0; 0] exlv2_l0.
Proof.
  exists [Nat; Tree], [exlv2_w1; exlv2_w2], [], exlv2_Θ, exlv2_Γ3, exlv2_Σ3, exlv2_C5, exlv2_A5, exlv2_N5, exlv2_U2,
    exlv2_MkW, [VVar exlv2_x; VVar exlv2_y], exlv2_tW, exlv2_A0, ∅, exlv2_Uf.
  split; [reflexivity|]. pose proof exlv2_valid_tmkw as Hv. apply adequacy_Data in Hv as (Hr & _). exact Hr.
Qed.

Lemma exlv2_N0_at ρ a0 : MkLoc a0 ρ ∈ exlv2_N0 → a0 = exlv2_Lw.
Proof. intros Ha. unfold exlv2_N0 in Ha. set_unfold in Ha. exlv2_dsj Ha; by simplify_eq Ha. Qed.

Theorem exlv2_site_tags :
  (∃ p0 a0, DestAt (DD := exlv2_DD) exlv2_tmain p0 (MkLoc a0 exlv2_ρ1) ∧ MkLoc a0 exlv2_ρ1 ∈ exlv2_N0 ∧
     Comparable exlv2_tmain (MkBnd p0 SIn) (MkBnd [1; 0] SIn)) ∧
  (∀ a0, MkLoc a0 exlv2_ρ1 ∈ exlv2_N0 → a0 = exlv2_Lw) ∧
  DestAt (DD := exlv2_DD) exlv2_tmain [0; 0; 1] exlv2_l1 ∧ exlv2_l1 ∈ exlv2_N0.
Proof.
  destruct exlv2_root as (_ & _ & Hb & _ & _ & _ & Hsub & Hfree).
  split_and!; [|apply exlv2_N0_at|exact exlv2_dest_succ|by_decide].
  exact (le_site_tags exlv2_tmain exlv2_Θ exlv2_G0 exlv2_Ω0 exlv2_main exlv2_tW exlv2_Ωf exlv2_valid_tmain exlv2_cc_tmain
    eq_refl exlv2_sc [0] (rlabel exlv2_ttags) exlv2_Θ exlv2_G0 exlv2_Ω0 exlv2_L1 exlv2_Lw exlv2_ρ1 Succ exlv2_e0 exlv2_t1
    exlv2_Ω1 [1; 0] exlv2_rout eq_refl eq_refl Hfree ltac:(discriminate) Hb Hsub).
Qed.

Theorem exlv2_site_field :
  (∃ p0 a0, DestAt (DD := exlv2_DD) exlv2_tmain p0 (MkLoc a0 exlv2_ρ0) ∧ MkLoc a0 exlv2_ρ0 ∈ exlv2_N0 ∧
     [1; 1; 0] `prefix_of` p0) ∧
  (∀ a0, MkLoc a0 exlv2_ρ0 ∈ exlv2_N0 → a0 = exlv2_Lw) ∧
  DestAt (DD := exlv2_DD) exlv2_tmain [1; 1; 0; 0] exlv2_l0 ∧ exlv2_l0 ∈ exlv2_N0.
Proof.
  destruct exlv2_root as (_ & _ & _ & _ & _ & _ & _ & Hfree).
  split_and!; [|apply exlv2_N0_at|exact exlv2_dest_mkw|by_decide].
  exact (le_site_field exlv2_tmain exlv2_Θ exlv2_G0 exlv2_Ω0 exlv2_main exlv2_tW exlv2_Ωf exlv2_valid_tmain exlv2_cc_tmain
    eq_refl exlv2_sc [1; 1] (rlabel exlv2_tf1) exlv2_Θ exlv2_G3 exlv2_Ω2 exlv2_w1 exlv2_Lw exlv2_ρ0 exlv2_MkW 1
    (MkLTy Nat exlv2_l1) exlv2_e4 exlv2_tW exlv2_Ωf eq_refl eq_refl Hfree).
Qed.

(** ** Item 3: the After site, at [Examples.PreservationLA]'s rooted T-Let ([FD = []])

    [exla_troot = let z : Box@L_o^{R_o} = (letloc Lc3^ρB = after(Tree@Lc2^ρB) in …) in k3]
    (the first premise [rq_tree {R_x} tA]), [ρB = R_o.(MkBox,1)]; the
    After node at [[0]], the body's input [[0; 0]] as [p_K]. *)

Lemma exlv2_la_sc : ScopeDisc (fill E3 eA).
Proof. apply (SinglyBound_ScopeDisc_main _ [] (MkAtom 120) (MkRegion 120)). by_decide. Qed.

Lemma exlv2_la_rout : ∀ y, y ∈ ac_U SoCal.Examples.PreservationLT.Ωd → pos_path (loc_pos y) = [].
Proof.
  intros y Hy. unfold SoCal.Examples.PreservationLT.Ωd in Hy. cbn in Hy. set_unfold in Hy.
  by destruct Hy as [-> | ->].
Qed.

Lemma exlv2_la_free : FreeAtom exla_troot Lc2.
Proof.
  exact (rootU_free (DD := DD) (FD := []) exla_troot Θh exla_Gs exla_Ωi (fill E3 eA) tBx SoCal.Examples.PreservationLT.Ωd
    exla_valid_troot exla_cc_troot eq_refl exlv2_la_sc lc2 ltac:(cbn; unfold UB0; set_solver)).
Qed.

Lemma exlv2_la_flow : Flow exla_troot (MkBnd [0] SIn) (MkBnd [0; 0] SIn).
Proof.
  assert (H0 : HasBnd exla_troot [0]) by hasbnd. assert (H00 : HasBnd exla_troot [0; 0]) by hasbnd.
  split_and!; [exact H0|exact H00|]. apply rtc_once.
  apply (G_body_in exla_troot [0] NAfterR); [reflexivity|unfold body_rule; tauto|exact H0|exact H00].
Qed.

(** The factored alternative is refuted here by the root input: [Lc2] is pending at no position of [D_root]'s input. *)
Lemma exlv2_la_not_pending ρ' : MkLoc Lc2 ρ' ∉ ac_N exla_Ωi.
Proof. cbn. unfold NA. intros H. set_unfold in H. exlv2_dsj H; simplify_eq H. Qed.

Theorem exlv2_la_site_after :
  ∃ p0 a0, DestAt (DD := DD) exla_troot p0 (MkLoc a0 ρB) ∧ MkLoc a0 ρB ∈ ac_N exla_Ωi ∧
    Comparable exla_troot (MkBnd p0 SIn) (MkBnd [0; 0] SIn).
Proof.
  destruct (le_site_after exla_troot Θh exla_Gs exla_Ωi (fill E3 eA) tBx SoCal.Examples.PreservationLT.Ωd exla_valid_troot
    exla_cc_troot eq_refl [0] (rlabel exla_tstep) _ _ _ _ _ _ _ _ _ _ [0; 0] exlv2_la_rout eq_refl exla_tstep_concl exlv2_la_free
    ltac:(discriminate) exlv2_la_flow) as (p0 & a0 & ρ' & Hd & HN & Hcmp & [->|(-> & _)]).
  - by exists p0, a0.
  - exfalso. exact (exlv2_la_not_pending ρ' HN).
Qed.

(** ** Item 2 at the existing rooted instances ([FD = []]): [le_carry_rooted] where [Examples.StepMeta]
       supplied [TAppNoPred]

    (a) [Examples.LERemoval]'s contract at the T-Let [exls_troot] itself, [E_out = □],
    [Q = {R₉}] ([exle_hyps_ls]); (b) [Examples.StepMeta]'s outer contract,
    [E_out = let x = □ in x], [p = [0]] ([exsm_hyps_outer]). The inner
    package is [lem_preservation_ls] at [Q' = {R₂}] in both. *)

Example exlv2_carry_rooted_Q :
  exlv_Q ≠ ∅ ∧
  ∃ k, StepRenOf [] exls_Θ exlv_S exls_M (ctx_comp CHole (CLet exlv_z tT CHole exlv_k3)) exls_e exls_Θ exls_M' exls_r k ∧
    k = SR_atom LT LF ∧
    (∀ l le, exsm_C1 !! l = Some le → exls_C !! l = None → l = lF ∧ le = LStart RT Tree) ∧
    TValid DD [] exsm_D2w ∧ ClauseComplete exsm_D2w.
Proof.
  destruct exsm_inner_pkg as (N'' & A''' & D'' & _ & Hpkg).
  destruct (le_carry_rooted bN exls_Θ exlv_S exls_M CHole exls_troot exls_Droot exls_Droot exlv_Q [] ∅ exlv_Σ exls_C
    exls_Ω exlv_z tT CHole exls_e exlv_k3 tT exls_Ωd ∅ exls_Utgt exls_Θ exlv_S exls_M' exls_r (ls_sd LT LF RT Tree)
    {[exlv_R2]} exls_tstep exls_Ω exls_Ω2 exls_r exlv_Σ exsm_C1 _ N'' _ A''' ∅ D'' exle_hyps_ls exsm_ls_meta eq_refl eq_refl
    Hpkg) as (k & mid & D1' & D2 & Ωin' & O1' & Ω1 & Ωo2 & Hk & Hren & Hbound & HD & Hc1 & Hc2 & HΩin & HΩ1 & HΩo2 & Hrest).
  pose proof (step_ren_unique _ _ _ _ _ _ _ _ _ _ _ Hk exlc_ls_ren) as ->.
  unfold exls_troot in HD. injection HD; intros; subst mid D1' D2.
  unfold exls_tk in Hc2. cbn [tconcl rlabel lconcl] in Hc2. injection Hc2; intros; subst Ω1 Ωo2.
  fold exls_tk in *. destruct Hrest as (Hv & Hcc & _).
  split; [unfold exlv_Q; set_solver|]. exists (SR_atom LT LF). split_and!; [exact Hk|reflexivity| |exact Hv|exact Hcc].
  intros l le H1 H2. destruct (Hbound l le H1 H2) as (L & e & c & He & HM0 & HM' & _).
  assert (Hl : l = lF) by (unfold exls_M' in HM'; exact (eq_sym (insert_fresh_eq exls_M lF l _ _ exls_M_LF HM0 HM'))).
  subst l. unfold exls_e in He. injection He as <- <- <-. split; reflexivity.
Qed.

Example exlv2_carry_rooted_outer :
  exsm_Eo ≠ CHole ∧
  StepRenOf [] exls_Θ exlv_S exls_M (ctx_comp exsm_Eo (CLet exlv_z tT CHole exlv_k3)) exls_e exls_Θ exls_M' exls_r
    (SR_atom LT LF) ∧
  (∀ l le, exsm_C1 !! l = Some le → exls_C !! l = None →
     ∃ L e c, exls_e = ELetLoc (MkLoc L (loc_pos l)) le e ∧ exls_M !! l = None ∧ exls_M' = <[l := c]> exls_M ∧
       loc_atom l ∈ sd_atoms (ls_sd LT LF RT Tree)) ∧
  TValid DD [] exsm_D2w ∧ ClauseComplete exsm_D2w.
Proof.
  destruct exsm_outer_pkg as (N'' & A''' & D'' & Hpkg).
  destruct (le_carry_rooted bN exls_Θ exlv_S exls_M exsm_Eo exls_troot exsm_Droot exls_troot ∅ [0] ∅ exlv_Σ exls_C
    exls_Ω exlv_z tT CHole exls_e exlv_k3 tT exls_Ωd ∅ exls_Utgt exls_Θ exlv_S exls_M' exls_r (ls_sd LT LF RT Tree)
    {[exlv_R2]} exls_tstep exls_Ω exls_Ω2 exls_r exlv_Σ exsm_C1 _ N'' _ A''' ∅ D'' exsm_hyps_outer exsm_metaO eq_refl
    eq_refl Hpkg) as (k & mid & D1' & D2 & Ωin' & O1' & Ω1 & Ωo2 & Hk & Hren & Hbound & HD & Hc1 & Hc2 & HΩin & HΩ1 & HΩo2
    & Hrest).
  pose proof (step_ren_unique _ _ _ _ _ _ _ _ _ _ _ Hk exsm_renO) as ->.
  unfold exls_troot in HD. injection HD; intros; subst mid D1' D2.
  unfold exls_tk in Hc2. cbn [tconcl rlabel lconcl] in Hc2. injection Hc2; intros; subst Ω1 Ωo2.
  fold exls_tk in *. destruct Hrest as (Hv & Hcc & _).
  split_and!; [discriminate|exact Hk|exact Hbound|exact Hv|exact Hcc].
Qed.

(** ** A nonempty inner focus: the program [P_B] with [E' = let u : Nat@L_w^{ρ₁} = □ in u]

    [let x : Nat@L_w^{ρ₁} = (let u : Nat@L_w^{ρ₁} = r in u) in e₂], [r] and
    [e₂] as above. The redex now stands at [p ++ 0 :: ctx_addr E' = [0; 0]] of
    D_root. Only the step-level results are applied here: an inner package
    at a nonempty focus is a let package, which is not available. *)

Definition exlv2_E' : Ctx := CLet exlv2_u exlv2_t1 CHole (EVal (VVar exlv2_u)).
Definition exlv2_e1B : Expr := ELet exlv2_u exlv2_t1 exlv2_r (EVal (VVar exlv2_u)).
Definition exlv2_mainB : Expr := ELet exlv2_x exlv2_t1 exlv2_e1B exlv2_e2.
Definition exlv2_tvu : rtree TLabel :=
  leaf RVar (MkEJ exlv2_Θ (MkTyCtx (<[exlv2_u := exlv2_t1]> ∅) (∅ ∪ {[exlv2_l1]}) exlv2_C0) exlv2_Ω1
    (EVal (VVar exlv2_u)) exlv2_t1 exlv2_Ω1).
Definition exlv2_tletu : rtree TLabel :=
  RNode (MkTLabel (RLet exlv2_Ω1) (JExp (MkEJ exlv2_Θ exlv2_G0 exlv2_Ω0 exlv2_e1B exlv2_t1 exlv2_Ω1)))
    [exlv2_ttags; exlv2_tvu].
Definition exlv2_tmainB : rtree TLabel :=
  RNode (MkTLabel (RLet exlv2_Ω1) (JExp (MkEJ exlv2_Θ exlv2_G0 exlv2_Ω0 exlv2_mainB exlv2_tW exlv2_Ωf)))
    [exlv2_tletu; exlv2_tlety].
Definition exlv2_PB : Top := MkTop exlv2_DD FDf exlv2_mainB.
Definition exlv2_tprogB : rtree TLabel :=
  RNode (MkTLabel (RProgram exlv2_Rw exlv2_Lw) (JProg (MkPrJ exlv2_Θ exlv2_PB exlv2_tW exlv2_Ωf)))
    [exlv2_tfun; exlv2_tmainB].

Lemma exlv2_fill_E' : fill exlv2_E' exlv2_r = exlv2_e1B.
Proof. reflexivity. Qed.

Lemma exlv2_valid_tmainB : TValid exlv2_DD FDf exlv2_tmainB.
Proof.
  assert (Hu : TValid exlv2_DD FDf exlv2_tletu).
  { apply adequacy_Let. exists exlv2_ttags, exlv2_tvu.
    split_and!; [done|apply exlv2_valid_ttags|apply exlv2_valid_var; [reflexivity|cbn; set_solver|tyat]|eprem|eprem]. }
  apply adequacy_Let. exists exlv2_tletu, exlv2_tlety.
  split_and!; [done|exact Hu|apply exlv2_valid_tlety|eprem|eprem].
Qed.

Lemma exlv2_cc_tmainB : ClauseComplete exlv2_tmainB.
Proof.
  intros p lab n Hl Hn. assert (H : AllNodes (λ lab, case_clauses lab = None) exlv2_tmainB)
    by (unfold exlv2_tmainB, exlv2_tletu, exlv2_tvu, exlv2_ttags, exlv2_tletz, exlv2_tzero, exlv2_tsucc, exlv2_tvz,
          exlv2_tlety, exlv2_tcall, exlv2_tf1, exlv2_tf2, exlv2_tmkw, exlv2_tvx, exlv2_tvy, leaf;
        repeat match goal with
        | |- AllNodes _ (RNode _ _) => apply AllNodes_node; split; [reflexivity|]
        | |- Forall _ _ => constructor
        end).
  by rewrite (H p lab Hl) in Hn.
Qed.

Lemma exlv2_valid_tprogB : TValid exlv2_DD FDf exlv2_tprogB.
Proof.
  apply adequacy_Program. split_and!.
  - unfold Rule_Program. simpl. split_and!.
    + done.
    + done.
    + apply exlv2_DD_wf.
    + apply NoDup_singleton.
    + repeat constructor.
    + reflexivity.
    + by exists exlv2_W.
    + set_solver.
    + intros x Hx. unfold exlv2_Uf in Hx. by apply elem_of_singleton in Hx as ->.
  - done.
  - intros [|i] fd k Hfd Hk; simpl in *; simplify_eq; try done. split; [apply exlv2_valid_tfun|done].
  - exists exlv2_tmainB. split_and!; [done|apply exlv2_valid_tmainB|]. simpl. split_and!; try done.
    + exists exlv2_W. split; [done|reflexivity].
    + exists exlv2_W. split; [done|reflexivity].
    + exact exlv2_seed.
Qed.

Theorem exlv2_admittedB : AdmittedWith exlv2_PB exlv2_b exlv2_Θ exlv2_tprogB exlv2_tW exlv2_Ωf.
Proof.
  refine (conj _ (conj _ (conj _ (conj _ _)))).
  - apply Consistent_iff. by_decide.
  - by_decide.
  - by_decide.
  - reflexivity.
  - split; [exact exlv2_valid_tprogB|reflexivity].
Qed.

Lemma exlv2_cfgB :
  CfgWFAt exlv2_DD FDf exlv2_b exlv2_Θ [] (init_menv exlv2_DD exlv2_b) exlv2_mainB exlv2_W exlv2_tmainB exlv2_G0
    exlv2_Ω0 exlv2_l0 exlv2_Ωf.
Proof.
  destruct (lem_initial_cfgwf_at _ _ _ _ _ _ exlv2_admittedB) as (ks & k & A0 & N0 & Oc & Ht & Hk & Hw & _).
  unfold exlv2_tprogB in Ht. injection Ht as <-. simpl in Hk. injection Hk as <-.
  pose proof Hw as (_ & _ & Hc & _). unfold exlv2_tmainB, exlv2_Ω0 in Hc. cbn in Hc. simplify_eq Hc. intros; subst.
  exact Hw.
Qed.

Theorem exlv2_hypsB :
  PresHyps exlv2_DD FDf exlv2_b exlv2_Θ [] (init_menv exlv2_DD exlv2_b) CHole exlv2_tmainB exlv2_tmainB exlv2_tmainB ∅ []
    exlv2_G0 exlv2_Ω0 exlv2_mainB exlv2_tW exlv2_Ωf ∅ exlv2_Uf.
Proof. exact (exle_hole_hyps _ _ _ _ _ _ _ _ _ _ _ _ _ exlv2_cfgB). Qed.

Lemma exlv2_scB : ScopeDisc exlv2_mainB.
Proof. exact (SinglyBound_ScopeDisc_main _ _ _ _ (proj1 (proj2 (proj2 exlv2_admittedB)))). Qed.

Lemma exlv2_HKB :
  label_at exlv2_tmainB (1 :: [0]) = Some (MkTLabel (RApp ts_f [] body_f)
    (JExp (MkEJ exlv2_Θ exlv2_G2 exlv2_Ω1 (EApp vf [exlv2_l2] []) (MkLTy Tree exlv2_l2) exlv2_Ω2))).
Proof. reflexivity. Qed.

Lemma exlv2_prefix00 l : [0; 0] `prefix_of` l → [0] `prefix_of` l.
Proof. intros H. etrans; [|exact H]. by exists [0]. Qed.

(** Items 3–5 at [E' ≠ □], with explicit addresses: the redex at [[0; 0]], the call at [[1; 0]]. *)
Theorem exlv2_inner_focus :
  exlv2_E' ≠ CHole ∧ ctx_addr exlv2_E' = [0] ∧ subtree_at exlv2_tmainB [0; 0] = Some exlv2_ttags ∧
  (∃ kR, subtree_at exlv2_tmainB ([] ++ 0 :: ctx_addr exlv2_E') = Some kR ∧ tconcl kR = tconcl exlv2_ttags) ∧
  AppAt exlv2_tmainB [1; 0] exlv2_l2 ∧ FreeAtom exlv2_tmainB exlv2_Lw ∧
  (∀ bb, BndIn exlv2_tmainB bb → [0] `prefix_of` b_addr bb → Flow exlv2_tmainB bb (MkBnd [1; 0] SIn)) ∧
  le_source (LAdvTags exlv2_l1 Succ) ≠ Some (MkLoc exlv2_Lw (pos_extend exlv2_ρ2 [κN1])) ∧
  ∃ p0 a0, DestAt (DD := exlv2_DD) exlv2_tmainB p0 (MkLoc a0 exlv2_ρ1) ∧ a0 = exlv2_Lw ∧
    Comparable exlv2_tmainB (MkBnd p0 SIn) (MkBnd [1; 0] SIn).
Proof.
  destruct (le_call_root (E' := exlv2_E') (r := exlv2_r) exlv2_hypsB [0] _ _ _ _ _ _ _ _ _ _ _ exlv2_HKB)
    as (ΩK0 & ΩK0' & _ & _ & _ & Happ & Hb).
  destruct (le_redex_root (E' := exlv2_E') (r := exlv2_r) exlv2_hypsB) as (kR & ΩR & τR & ΩR' & Hs & _ & _ & _).
  pose proof (le_first_before_second (E' := exlv2_E') (r := exlv2_r) exlv2_hypsB [0] Hb) as Hord.
  pose proof (le_out_free (E' := exlv2_E') (r := exlv2_r) exlv2_hypsB [0] exlv2_L1 exlv2_ρ1 (LAdvTags exlv2_l1 Succ)
    exlv2_e0 exlv2_l2 exlv2_ρ1 eq_refl eq_refl Happ) as Hfree.
  pose proof (le_value_root (E' := exlv2_E') (r := exlv2_r) exlv2_hypsB exlv2_L1 exlv2_ρ1 (LAdvTags exlv2_l1 Succ)
    exlv2_e0 eq_refl [0] ts_f [] body_f exlv2_Θ exlv2_G2 exlv2_Ω1 vf [exlv2_l2] [] (MkLTy Tree exlv2_l2) exlv2_Ω2
    exlv2_HKB [κN1] exlv2_HP ltac:(discriminate)) as Hval.
  destruct (le_site_tags exlv2_tmainB exlv2_Θ exlv2_G0 exlv2_Ω0 exlv2_mainB exlv2_tW exlv2_Ωf exlv2_valid_tmainB
    exlv2_cc_tmainB eq_refl exlv2_scB [0; 0] (rlabel exlv2_ttags) exlv2_Θ exlv2_G0 exlv2_Ω0 exlv2_L1 exlv2_Lw exlv2_ρ1 Succ
    exlv2_e0 exlv2_t1 exlv2_Ω1 [1; 0] exlv2_rout eq_refl eq_refl Hfree ltac:(discriminate) Hb
    (λ bb Hbb Hpre, Hord bb Hbb (exlv2_prefix00 _ Hpre)))
    as (p0 & a0 & Hd & HN & Hcmp).
  split_and!; [discriminate|reflexivity|reflexivity| |exact Happ|exact Hfree|exact Hord|exact Hval|].
  - exists kR. split; [exact Hs|]. cbn in Hs. injection Hs as <-. reflexivity.
  - exists p0, a0. split_and!; [exact Hd|exact (exlv2_N0_at _ _ HN)|exact Hcmp].
Qed.
