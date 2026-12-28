(** * Supporting lemmas for D-LetRegion preservation: examples

    Structural tests run an exported theorem on an actual derivation or
    state; predicate-only tests are about the predicates alone.

    Structural:
    - [ex_let_mid] (lem:strengthen-region): across T-Let nodes whose
      intermediate states hold a member at [Q]; the masked intermediate
      states, root and clause-completeness.
    - [ex_two_regions]: [|Q| = 2], a local [letregion] outside [Q],
      [Θ₂] with an entry removed and one added inside [Q], [Γ] and [C]
      naming a region of [Q].
    - [ex_cone_prefix] (lem:allocpos-cone): a key at a nonempty path,
      the union characterization, nested cones.
    - [ex_consume_vs_mask] (lem:claim-removal): one derivation with a
      consuming T-DataConstructor and a masking T-LetRegion.
    - [ex_case_provenance]: provenance through a clause of a T-Case.
    - [ex_fresh_value_family] (lem:env-in-config): names only in a
      constraint value and only in an allocation family.
    - Failures: [fail_bound_in_Q] ([Q] binds in the subject),
      [fail_sigma_at_Q] ([Σ] at [Q]), [fail_theta_off_Q] ([Θ₂] disagrees
      off [Q]).

    Predicate-only: [ex_cursor_formation] (cursor independence needs
    formation), [ex_mixed_object] (avoidance is per name). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax Decide
  Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Resolve Results.Resolve Traversal Deriv Results.Deriv
  Chains Results.Chains Typing Results.Typing Coherent Results.Coherent Results.AllocDomain Results.OutputAtoms
  Flow Results.Flow Results.Nursery Rename Prepare Results.ClaimFlow Results.Weaken Results.WorldWeaken
  Results.StrengthenRegion Results.StrengthenMasks Results.AllocPosCone Results.ClaimRemoval Results.EnvInConfig
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.TypingMore.
From SoCal Require Examples.PendingOut Examples.ClaimMask Examples.ResultRoot Examples.ClaimDescends
  Examples.EntryFollows.

(** ** The body of [g], weakened at a region [R_Q] it never names

    [tb] is [Examples.ClaimMask.tb]: [Examples.PendingOut]'s
    [letregion R₅ : P in letloc L₅^{R₅} = start R₅ in
       let y = Leaf L_h^{R_h} in let q = MkP L₅^{R₅} in y]
    at [Θ_g = {R_h ↦ Tree, R_o ↦ Tree}]. [tW] adds, by lem:weaken, a
    [Γ] entry [z : P@L_Q^{R_Q}], a [C] entry [L_C^{R_Q} ↦ start R_Q] and
    a consumable [L_Q^{R_Q}] to every [U] — including both T-Let
    intermediate states. *)

Notation Rh := (MkRegion 81).
Notation Lh := (MkAtom 81).
Notation Rg5 := (MkRegion 82).
Notation Lg5 := (MkAtom 82).
Notation Ro := (MkRegion 84).
Notation lh := (MkLoc Lh (MkPos Rh [])).
Notation lg5 := (MkLoc Lg5 (MkPos Rg5 [])).
Notation RQ := (MkRegion 230).
Notation LQ := (MkAtom 230).
Notation LC := (MkAtom 231).
Notation vzq := (MkVar 230).
Notation lq := (MkLoc LQ (MkPos RQ [])).
Notation lcq := (MkLoc LC (MkPos RQ [])).

Notation tb := Examples.ClaimMask.tb.
Notation Θg := Examples.PendingOut.Θg.
Notation FDg := Examples.PendingOut.FDg.
Notation A0 := Examples.PendingOut.A0.
Notation N0g := Examples.PendingOut.N0.
Notation eg := (Examples.PendingOut.body_g Rg5 Lg5 (MkVar 82) (MkVar 83)).
Notation tg := (MkLTy Tree lh).

Definition wQ : Wk := MkWk {[vzq := MkLTy P lq]} ∅ {[lcq := LStart RQ P]} {[lq]}.
Definition tW : rtree TLabel := wk_tree wQ tb.
Definition GW : TyCtx := MkTyCtx (∅ ∪ {[vzq := MkLTy P lq]}) (∅ ∪ ∅) (∅ ∪ {[lcq := LStart RQ P]}).
Definition ΩW : AlCtx := wk_al wQ (MkAlCtx A0 N0g ∅).
Definition ΩW' : AlCtx := wk_al wQ (MkAlCtx A0 ∅ {[lh]}).

Ltac names_avoid := let n := fresh "n" in let Hn := fresh "Hn" in
  intros n Hn; cbn [loc_names pos_names locexpr_names lty_names loc_atom loc_pos pos_region] in Hn;
  repeat (apply elem_of_cons in Hn as [->|Hn]; [by_decide|]); by apply elem_of_nil in Hn.

Lemma tW_valid_concl :
  TValid DD FDg tW ∧ tconcl tW = JExp (MkEJ Θg GW ΩW eg tg ΩW') ∧ ClauseComplete tW.
Proof.
  destruct (weaken_all DD FDg wQ tb Θg ∅ ∅ ∅ (MkAlCtx A0 N0g ∅) eg tg (MkAlCtx A0 ∅ {[lh]})
    Examples.ClaimMask.valid_tb eq_refl) as (Hv & Hc & Hcc & _).
  - unfold AvdAll, wQ. cbn [wk_G wk_S wk_C wk_V]. split_and!.
    + intros y s Hy _. apply lookup_singleton_Some in Hy as [_ <-]. names_avoid.
    + intros l Hl. set_solver.
    + intros k le Hk _. apply lookup_singleton_Some in Hk as [<- <-]. split; names_avoid.
    + intros l ->%elem_of_singleton. names_avoid.
  - intros l Hl. unfold wQ in Hl. cbn [wk_V] in Hl. apply elem_of_singleton in Hl as ->. by_decide.
  - apply CRootOK_inert. intros k le Hk. unfold wQ in Hk. cbn [wk_C] in Hk. apply lookup_singleton_Some in Hk as [_ <-]. done.
  - split_and!; [exact Hv|exact Hc|apply Hcc, Examples.ClaimMask.cc_tb].
Qed.

Lemma valid_tW : TValid DD FDg tW.
Proof. apply tW_valid_concl. Qed.
Lemma concl_tW : tconcl tW = JExp (MkEJ Θg GW ΩW eg tg ΩW').
Proof. apply tW_valid_concl. Qed.

Lemma Σ_GW l : l ∈ tc_S GW → False.
Proof. unfold GW. cbn [tc_S]. set_solver. Qed.

(** ** 1. Across a T-Let whose intermediate states hold [Q]'s material
    (structural)

    [Q = {R_Q}], [Θ₂ = Θ_g]. Both T-Let intermediate states of [tW] (at
    [[0;0]] and [[0;0;1]]) contain [L_Q^{R_Q}]; [lem_strengthen_region_fin]
    returns a valid derivation whose intermediate states, rule data of the
    T-Let nodes, are the masks of [tW]'s, without [L_Q^{R_Q}] and with
    [L_h^{R_h}]. The root's input and output are masked; [Γ, Σ, C], the
    subject and the result are kept. *)

Definition Q1 : gset Region := {[RQ]}.
Notation Q1p := (λ R, R ∈ Q1).
Definition tS1 : rtree TLabel := sq_tree Q1p Θg tW.

Lemma not_in_eg (Qs : gset Region) : (∀ R, R ∈ Qs → R = RQ ∨ R = Ro) → ∀ R, R ∈ Qs → NRegion R ∉ expr_names eg.
Proof. intros HQ R HR. destruct (HQ R HR) as [->| ->]; by_decide. Qed.

(** Membership in an executable mask, without evaluating the filter. *)
Ltac umask_in := unfold o_mask; cbn [ac_U]; apply (proj2 (u_mask_spec _ _ _)); split; by_decide.
Ltac umask_out := unfold o_mask; cbn [ac_U]; let Hx := fresh in
  intros Hx; apply (proj1 (u_mask_spec _ _ _)) in Hx as [_ Hx]; apply Hx; by_decide.

Example ex_let_mid :
  TValid DD FDg tS1 ∧ tconcl tS1 = JExp (MkEJ Θg GW (o_mask Q1p ΩW) eg tg (o_mask Q1p ΩW')) ∧
  lq ∈ ac_U ΩW' ∧ lq ∉ ac_U (o_mask Q1p ΩW') ∧ lh ∈ ac_U (o_mask Q1p ΩW') ∧
  (∃ mid, lrule <$> label_at tW [0; 0] = Some (RLet mid) ∧ lq ∈ ac_U mid ∧
     lrule <$> label_at tS1 [0; 0] = Some (RLet (o_mask Q1p mid)) ∧
     lq ∉ ac_U (o_mask Q1p mid) ∧ lh ∈ ac_U (o_mask Q1p mid)) ∧
  (∃ mid, lrule <$> label_at tW [0; 0; 1] = Some (RLet mid) ∧ lq ∈ ac_U mid ∧
     lrule <$> label_at tS1 [0; 0; 1] = Some (RLet (o_mask Q1p mid)) ∧
     lq ∉ ac_U (o_mask Q1p mid) ∧ lh ∈ ac_U (o_mask Q1p mid) ∧ lg5 ∈ ac_U (o_mask Q1p mid)) ∧
  (ClauseComplete tS1 ↔ ClauseComplete tW).
Proof.
  destruct (lem_strengthen_region_fin DD FDg Q1 tW Θg Θg GW ΩW eg tg ΩW' valid_tW concl_tW) as [Hv Hc].
  - apply not_in_eg. intros R ->%elem_of_singleton. by left.
  - intros l Hl. by apply Σ_GW in Hl.
  - done.
  - split_and!; [exact Hv|exact Hc|by_decide|umask_out|umask_in| | |].
    + eexists. split_and!; [reflexivity|by_decide|reflexivity|umask_out|umask_in].
    + eexists. split_and!; [reflexivity|by_decide|reflexivity|umask_out|umask_in|umask_in].
    + apply (ClauseComplete_sq Q1p Θg tW tS1). apply sq_tree_spec.
Qed.

(** ** 2–4. Two removed regions, a local binder outside [Q], [Θ₂] changed
    inside [Q], [Γ] and [C] mentioning [Q] (structural)

    [Q = {R_Q, R_o}] (two regions), [Θ₂ = Θ_g[R_o removed][R_Q ↦ Tree]]:
    [Θ₂] drops [Θ_g]'s entry at [R_o ∈ Q] and adds one at [R_Q ∈ Q], and
    agrees with [Θ_g] everywhere else. The subject's own [letregion R₅]
    is not in [Q]; the strengthened tree's body node stands at
    [Θ₂[R₅ ↦ P]]. [tW]'s [Γ] ([z : P@L_Q^{R_Q}]) and [C]
    ([L_C^{R_Q} ↦ start R_Q]) name [R_Q] — the source does not restrict
    them — and are kept unchanged. *)

Definition Q2 : gset Region := {[RQ; Ro]}.
Notation Q2p := (λ R, R ∈ Q2).
Definition Θ2 : Theta := <[RQ := Tree]> (delete Ro Θg).
Definition tS2 : rtree TLabel := sq_tree Q2p Θ2 tW.

Lemma Θ2_agree R : R ∉ Q2 → Θ2 !! R = Θg !! R.
Proof.
  intros HR. assert (RQ ≠ R ∧ Ro ≠ R) as [H1 H2] by (unfold Q2 in HR; set_solver).
  unfold Θ2. by rewrite lookup_insert_ne, lookup_delete_ne.
Qed.

Example ex_two_regions :
  TValid DD FDg tS2 ∧ tconcl tS2 = JExp (MkEJ Θ2 GW (o_mask Q2p ΩW) eg tg (o_mask Q2p ΩW')) ∧
  (* two distinct regions removed *)
  RQ ∈ Q2 ∧ Ro ∈ Q2 ∧ RQ ≠ Ro ∧
  (* an unrelated local binder in the subject *)
  NRegion Rg5 ∈ expr_binders eg ∧ Rg5 ∉ Q2 ∧
  (∃ lab, label_at tS2 [0] = Some lab ∧ lrule lab = RStart ∧ judg_theta (lconcl lab) = <[Rg5 := P]> Θ2) ∧
  (* Θ₂ differs from Θ_g inside Q: an entry removed, an entry added *)
  Θg !! Ro = Some Tree ∧ Θ2 !! Ro = None ∧ Θg !! RQ = None ∧ Θ2 !! RQ = Some Tree ∧
  (* Γ and C name R_Q, and are kept *)
  NRegion RQ ∈ tenv_names (tc_G GW) ∧ NRegion RQ ∈ cenv_names (tc_C GW) ∧
  lq ∈ ac_U ΩW' ∧ lq ∉ ac_U (o_mask Q2p ΩW') ∧ lh ∈ ac_U (o_mask Q2p ΩW').
Proof.
  destruct (lem_strengthen_region_fin DD FDg Q2 tW Θg Θ2 GW ΩW eg tg ΩW' valid_tW concl_tW) as [Hv Hc].
  - apply not_in_eg. unfold Q2. intros R HR. set_solver.
  - intros l Hl. by apply Σ_GW in Hl.
  - apply Θ2_agree.
  - split_and!; [exact Hv|exact Hc|unfold Q2; set_solver|unfold Q2; set_solver|done|by_decide|by_decide| |
      reflexivity|reflexivity|reflexivity|reflexivity|by_decide| |by_decide|umask_out|umask_in].
    + eexists. split_and!; reflexivity.
    + unfold GW. cbn [tc_C]. apply elem_of_cenv_names. exists lcq, (LStart RQ P). split; [|left; by_decide].
      rewrite lookup_union_r by apply lookup_empty. apply lookup_singleton.
Qed.

(** ** 9(a). [Q] in the subject: a bound region (structural failure)

    [Q = {R₅}], the region [tb] binds. [Σ] is empty and the [Θ]
    hypothesis holds at both [Θ₂] below.
    - [Θ₂ = Θ_g[R₅ ↦ P]] (changed only inside [Q]): no derivation of the
      subject exists at [Θ₂] at all, whatever [Γ], [A], [N], [U] and
      result, since T-LetRegion needs [Θ₂(R₅)] undefined. This is the
      necessity witness.
    - [Θ₂ = Θ_g]: masking leaves [tb]'s root unchanged, so [tb] itself
      meets the conclusion. Only same-shape transport fails: every masked
      counterpart of [tb] is invalid, because the body's input [A] loses
      [R₅]'s entry while T-LetRegion asks for the root's [A] with
      [R₅ ↦ φ] inserted. *)

Definition Q5 : gset Region := {[Rg5]}.

Lemma no_valid_mask_binder t' : SQ (λ R, R ∈ Q5) Θg tb t' → ¬ TValid DD FDg t'.
Proof.
  destruct t' as [[r' J'] ks']. intros Hsq Hv. apply SQ_node in Hsq as (HR & HJ & Hks).
  unfold Examples.ClaimMask.tb, Examples.PendingOut.t_body in HR, HJ, Hks. cbn [lrule lconcl rlabel] in HR, HJ, Hks.
  destruct r'; simpl in HR; try contradiction.
  destruct J' as [[Θc Gc [Am Nm Um] ec tc Oc]|[]|[]|[]]; simpl in HJ; try contradiction.
  destruct HJ as (-> & -> & (HAm & _ & _) & -> & -> & _).
  apply adequacy_LetRegion in Hv as (_ & k & -> & _ & Hp).
  apply Forall2_cons in Hks as [Hk _]. apply SQ_root in Hk as [_ HJk].
  unfold Examples.PendingOut.t_start in HJk. cbn [lrule lconcl rlabel tconcl] in HJk.
  destruct (tconcl k) as [[Θk Gk [Ak Nk Uk] ek τk Ok]|[]|[]|[]]; simpl in HJk; try contradiction; [|done..].
  destruct HJk as (_ & _ & (HAk & _ & _) & _). destruct Hp as (_ & _ & HA & _). cbn [ac_A] in HAm, HAk.
  unfold a_insert in HA. rewrite (proj1 (HAm Rg5) ltac:(unfold Q5; set_solver)) in HA. simpl in HA.
  specialize (HA Rg5). rewrite lookup_insert, (proj1 (HAk Rg5) ltac:(unfold Q5; set_solver)) in HA. exact HA.
Qed.

Lemma typing_letregion_none FD Θ G Ω R τa e t Ω' :
  Typing DD FD (JExp (MkEJ Θ G Ω (ELetRegion R τa e) t Ω')) → Θ !! R = None.
Proof.
  inversion 1; subst; try (destruct G; simpl in *; done).
  match goal with Hr : Rule_LetRegion _ _ _ |- _ => destruct Hr as [HR _]; exact HR end.
Qed.

Example fail_bound_in_Q :
  NRegion Rg5 ∈ expr_names eg ∧ (∀ R, R ∉ Q5 → <[Rg5 := P]> Θg !! R = Θg !! R) ∧
  (∀ G Ω τ Ω', ¬ Typing DD FDg (JExp (MkEJ (<[Rg5 := P]> Θg) G Ω eg τ Ω'))) ∧
  (∀ G Ω τ Ω' t, tconcl t = JExp (MkEJ (<[Rg5 := P]> Θg) G Ω eg τ Ω') → ¬ TValid DD FDg t) ∧
  ¬ TValid DD FDg (sq_tree (λ R, R ∈ Q5) Θg tb) ∧ ∀ t', SQ (λ R, R ∈ Q5) Θg tb t' → ¬ TValid DD FDg t'.
Proof.
  assert (Hn : ∀ G Ω τ Ω', ¬ Typing DD FDg (JExp (MkEJ (<[Rg5 := P]> Θg) G Ω eg τ Ω'))).
  { intros G Ω τ Ω' H. apply typing_letregion_none in H. by rewrite lookup_insert in H. }
  split_and!; [by_decide| |exact Hn| |apply no_valid_mask_binder, sq_tree_spec|apply no_valid_mask_binder].
  - intros R HR. rewrite lookup_insert_ne; [done|]. intros <-. apply HR. unfold Q5. set_solver.
  - intros G Ω τ Ω' t Ht Hv. apply (Hn G Ω τ Ω'). rewrite <-Ht. by apply tree_Typing.
Qed.

(** ** 5. Allocation cones below a key at a nonempty path (structural on
    [M₄]; the malformed map is predicate-only)

    [M₄] ([Examples.ClaimDescends]) at [Θ_h = {.., R_o ↦ Box}] has the key
    [L_o^{R_o}] (a [Box] cursor) and three keys at [ρ = R_o.(MkBox,1)], a
    nonempty prefix [π₀ = (MkBox,1)] of type [Tree]. The cone of
    [Lc3^ρ] contains [R_o.(MkBox,1).(Node,1)]; the cone below
    [L_o^ρ], a position of [L_o^{R_o}]'s cone, lies inside [L_o^{R_o}]'s
    ([keycone_nested]); [allocpos_nested] reads the position as
    allocated. Formation ([MKeysTyped], from [Examples.EntryFollows]) is
    supplied, never assumed. *)

Notation RoB := (MkRegion 92).
Notation LoB := (MkAtom 92).
Notation ΘH := Examples.ResultRoot.Θh.
Notation M4 := Examples.ClaimDescends.M4.
Notation lo0 := (MkLoc LoB (MkPos RoB [])).
Notation lc3 := (MkLoc (MkAtom 203) (MkPos RoB [MkKey MkBox 1])).
Notation ρB := (MkPos RoB [MkKey MkBox 1]).
Notation ρBN := (MkPos RoB [MkKey MkBox 1; MkKey Node 1]).

Lemma cone_B1 : @KeyCone DD ΘH lo0 ρB.
Proof.
  split; [done|]. exists Box, Box, [MkKey MkBox 1]. split_and!; [reflexivity|constructor| |reflexivity].
  apply Examples.ClaimDescends.paths_Box. tauto.
Qed.

Lemma cone_N1 a : @KeyCone DD ΘH (MkLoc a ρB) ρBN.
Proof.
  split; [done|]. exists Box, Tree, [MkKey Node 1].
  split_and!; [reflexivity|apply type_at_exact_spec; reflexivity|apply PathOf_Tree_N1|reflexivity].
Qed.

Example ex_cone_prefix :
  pos_path (loc_pos lc3) ≠ [] ∧ M4 !! lc3 = Some (cTree 2 1) ∧
  @KeyCone DD ΘH lc3 ρBN ∧ AllocPos DD ΘH M4 ρBN ∧
  (∀ ρ, AllocPos DD ΘH M4 ρ ↔ @ConeUnion DD ΘH M4 ρ) ∧
  (* nesting: the cone below a position of L_o^{R_o}'s cone lies in it *)
  @KeyCone DD ΘH lo0 ρB ∧ @KeyCone DD ΘH (MkLoc LoB ρB) ρBN ∧ @KeyCone DD ΘH lo0 ρBN ∧
  M4 !! lo0 = Some (cBox 0 0 0 0).
Proof.
  pose proof Examples.EntryFollows.M4_keys as Hty.
  split_and!; [done|reflexivity|apply cone_N1| | |apply cone_B1|apply cone_N1| |reflexivity].
  - apply (allocpos_nested M4 lo0 (cBox 0 0 0 0) ρB ρBN Hty eq_refl cone_B1 (cone_N1 LoB)).
  - intros ρ. by apply lem_allocpos_cone.
  - apply (keycone_nested lo0 ρB ρBN cone_B1 (cone_N1 LoB)).
Qed.

(** Cursor independence, and why it needs formation. [Mg], [Mg'] key
    [L_o^{R_o}] with two different [Box] cursors: same allocated positions
    ([allocpos_cursor_indep]). [Mbad] keys the same position with a [P]
    cursor, which does not project along [(MkBox,1)]: [R_o.(MkBox,1)] is in
    its cone union but not allocated, so [Mbad] is not well-formed and the
    independence claim fails between [Mg] and [Mbad] (predicate-only). *)

Definition Mg : MEnv := {[lo0 := cBox 0 0 0 0]}.
Definition Mg' : MEnv := {[lo0 := cBox 1 2 3 4]}.
Definition Mbad : MEnv := {[lo0 := cP 0]}.

Lemma box_keys c : IsCursor DD Box c → MKeysTyped DD ΘH {[lo0 := c]}.
Proof.
  intros Hc l c' Hl. apply lookup_singleton_Some in Hl as [<- <-]. exists Box, Box. split_and!; [reflexivity|constructor|done].
Qed.

Lemma Mbad_not_B1 : ¬ AllocPos DD ΘH Mbad ρB.
Proof.
  intros (Lx & c & π0 & π1 & τR & τ0 & c0 & Hl & Hp & _ & _ & _ & Hproj). simpl in *.
  unfold Mbad in Hl. apply lookup_singleton_Some in Hl as [Heq <-]. injection Heq as _ <-.
  simpl in Hp. subst π1. compute in Hproj. discriminate Hproj.
Qed.

Example ex_cursor_formation :
  MKeysTyped DD ΘH Mg ∧ MKeysTyped DD ΘH Mg' ∧ (∀ ρ, AllocPos DD ΘH Mg ρ ↔ AllocPos DD ΘH Mg' ρ) ∧
  AllocPos DD ΘH Mg ρB ∧
  @ConeUnion DD ΘH Mbad ρB ∧ ¬ AllocPos DD ΘH Mbad ρB ∧ ¬ MKeysTyped DD ΘH Mbad ∧
  ¬ (∀ ρ, AllocPos DD ΘH Mg ρ ↔ AllocPos DD ΘH Mbad ρ).
Proof.
  assert (Hg : MKeysTyped DD ΘH Mg) by apply box_keys, cBox_IsCursor.
  assert (Hg' : MKeysTyped DD ΘH Mg') by apply box_keys, cBox_IsCursor.
  assert (Hcu : ∀ c, @ConeUnion DD ΘH {[lo0 := c]} ρB)
    by (intros c; exists lo0, c; split; [apply lookup_singleton|apply cone_B1]).
  assert (HgB : AllocPos DD ΘH Mg ρB) by (apply allocpos_cone_sup; [done|apply Hcu]).
  split_and!; [done|done| |done|apply Hcu|apply Mbad_not_B1| |].
  - intros ρ. apply allocpos_cursor_indep; [done|done|]. intros ρ0. unfold Mg, Mg'.
    split; intros (l & c & Hl & <-); apply lookup_singleton_Some in Hl as [<- _];
      eexists _, _; (split; [apply lookup_singleton|reflexivity]).
  - intros Hb. apply Mbad_not_B1, allocpos_cone_sup; [done|apply Hcu].
  - intros H. apply Mbad_not_B1, H, HgB.
Qed.

(** ** 6. Constructor consumption versus local-region masking, in one
    derivation (structural)

    [tR] is
    [letregion R_b : Tree in letloc L_b^{R_b} = start R_b in
       let r : Tree@L_b^{R_b} = e₁ in w]
    at [Θ_o = {R_w ↦ P}], [w : P@L_w^{R_w}], built here around
    [Examples.Typing.t1] (the derivation of [e₁], whose [Node] at the
    root region consumes [L_f^{R_b.(Node,1)}], [L₂^{R_b}], [L₃^{R_b}]),
    moved to [Θ_o[R_b ↦ Tree]] by lem:world-weaken and given [w] by
    lem:weaken-gs. The [Node] at [c₇] consumes [L₂^{R_b}]
    ([Consumes_exact]: its chain location); the root T-LetRegion masks
    [L_b^{R_b}], the [Node]'s destination: it is in the body's output and
    not in the root's, at [R_b.ε], and no node consumes it. *)

Notation Rw := (MkRegion 240).
Notation Lw2 := (MkAtom 240).
Notation vw2 := (MkVar 240).
Notation vr := (MkVar 241).
Notation lw2 := (MkLoc Lw2 (MkPos Rw [])).
Notation tw2 := (MkLTy P lw2).

Definition Θo : Theta := {[Rw := P]}.
Definition Θi : Theta := <[Rb := Tree]> Θo.
Definition Γw : TEnv := {[vw2 := tw2]}.
Definition Σw : LocSet := {[lw2]}.

Definition t1K : rtree TLabel := ww_tree Θi (wk_tree (MkWk Γw Σw ∅ ∅) t1).
Definition eL : Expr := ELet vr tT e1 (EVal (VVar vw2)).
Definition eS : Expr := ELetLoc (lr Lb) (LStart Rb Tree) eL.
Definition eR : Expr := ELetRegion Rb Tree eS.
Definition Ωe : AlCtx := MkAlCtx ∅ ∅ ∅.

Definition tvar2 : rtree TLabel :=
  leaf RVar (MkEJ Θi (MkTyCtx (<[vr := tT]> Γw) (Σw ∪ {[lr Lb]}) C0) Ωf (EVal (VVar vw2)) tw2 Ωf).
Definition tletR : rtree TLabel :=
  RNode (MkTLabel (RLet Ωf) (JExp (MkEJ Θi (MkTyCtx Γw Σw C0) Ω0 eL tw2 Ωf))) [t1K; tvar2].
Definition tstR : rtree TLabel :=
  RNode (MkTLabel RStart (JExp (MkEJ Θi (MkTyCtx Γw Σw ∅) (MkAlCtx {[Rb := Unstarted]} ∅ ∅) eS tw2 Ωf))) [tletR].
Definition tR : rtree TLabel :=
  RNode (MkTLabel (RLetRegion (Ac Lb) {[lr Lb]}) (JExp (MkEJ Θo (MkTyCtx Γw Σw ∅) Ωe eR tw2 Ωe))) [tstR].

Lemma t1K_ok : TValid DD [] t1K ∧ tconcl t1K = JExp (MkEJ Θi (MkTyCtx Γw Σw C0) Ω0 e1 tT Ωf).
Proof.
  destruct (lem_weaken_gs_strong DD [] t1 Θb ∅ ∅ C0 Ω0 e1 tT Ωf Γw Σw valid_t1 eq_refl) as (Hv & Hc & _).
  - apply map_empty_subseteq.
  - set_solver.
  - intros y s Hy _. unfold Γw in Hy. apply lookup_singleton_Some in Hy as [_ <-]. names_avoid.
  - intros l Hl _. unfold Σw in Hl. apply elem_of_singleton in Hl as ->. names_avoid.
  - split.
    + apply TValid_ww; [exact Hv|]. rewrite Hc. split.
      * intros R τ H. cbn [judg_theta ej_theta] in H. unfold Θb in H. apply lookup_singleton_Some in H as [<- <-]. reflexivity.
      * intros R HR [τ HΘ]. unfold Θi, Θo in HΘ. apply lookup_insert_Some in HΘ as [[<- _]|[_ HΘ]]; [done|].
        apply lookup_singleton_Some in HΘ as [<- _]. by_decide.
    + unfold t1K. rewrite tconcl_ww, Hc. reflexivity.
Qed.

Lemma PathsReg_Θi π : PathsReg DD Θi Rb π ↔ π = [] ∨ π = [κN1].
Proof.
  unfold PathsReg. assert (HΘ : Θi !! Rb = Some Tree) by reflexivity. rewrite HΘ. split.
  - intros (τR & [= <-] & Hp). by apply paths_Tree.
  - intros Hp. exists Tree. split; [done|]. by apply paths_Tree.
Qed.

Lemma fresh_Γw a : (∀ n, n ∈ lty_names tw2 → n ≠ a) → a ≠ NVar vw2 → Fresh a (tenv_names Γw).
Proof.
  intros H1 H2. apply Fresh_tenv_iff. intros x t Hx. unfold Γw in Hx. apply lookup_singleton_Some in Hx as [<- <-].
  split; [done|]. intros Hn. by apply (H1 a Hn).
Qed.

Lemma fresh_Σw a : (∀ n, n ∈ loc_names lw2 → n ≠ a) → Fresh a (locset_names Σw).
Proof. intros H. apply Fresh_locset_iff. intros x Hx Hn. unfold Σw in Hx. apply elem_of_singleton in Hx as ->. by apply (H a Hn). Qed.

Lemma fresh_set0 a : Fresh a (locset_names ∅).
Proof. apply Fresh_locset_iff. intros x Hx. set_solver. Qed.

Lemma fresh_cenv0 a : Fresh a (cenv_names ∅).
Proof. intros H. apply elem_of_cenv_names in H as (l & le & Hl & _). by rewrite lookup_empty in Hl. Qed.

Ltac names_ne := let n := fresh "n" in let Hn := fresh "Hn" in
  intros n Hn; cbn [loc_names pos_names lty_names loc_atom loc_pos pos_region lty_loc] in Hn;
  repeat (apply elem_of_cons in Hn as [->|Hn]; [discriminate|]); by apply elem_of_nil in Hn.

Lemma valid_tR : TValid DD [] tR.
Proof.
  destruct t1K_ok as [Hv1 Hc1].
  assert (Hvar : TValid DD [] tvar2).
  { apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|set_solver|tyat|reflexivity]. }
  assert (Hlet : TValid DD [] tletR).
  { apply adequacy_Let. exists t1K, tvar2. split_and!; [done|exact Hv1|exact Hvar| |eprem]. rewrite Hc1. eprem. }
  assert (Hst : TValid DD [] tstR).
  { apply adequacy_Start. split.
    - unfold Rule_Start. simpl. split_and!.
      + done.
      + exists Tree. split_and!; [reflexivity|constructor|]. left. split; reflexivity.
      + reflexivity.
      + unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
        split_and!; [apply fresh_Γw; [names_ne|discriminate]|apply fresh_Σw; names_ne|apply fresh_cenv0| |
          apply fresh_set0|apply fresh_set0].
        apply AFresh_atom. intros r f π L' HA _. apply lookup_singleton_Some in HA as [_ [=]].
      + set_solver.
      + done.
    - exists tletR. split_and!; [done|exact Hlet|]. simpl. split_and!; try done.
      intros x. unfold N0. split.
      + intros Hx. set_unfold in Hx. right. destruct Hx as [->| ->]; [exists []|exists [κN1]];
          (split; [apply PathsReg_Θi; by (left + right)|done]).
      + intros [Hx|(π & Hp & ->)]; [set_solver|]. apply PathsReg_Θi in Hp as [->| ->]; set_solver. }
  apply adequacy_LetRegion. split.
  - unfold Rule_LetRegion. simpl. split_and!.
    + reflexivity.
    + unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
      split_and!; [apply fresh_Γw; [names_ne|discriminate]|apply fresh_Σw; names_ne|apply fresh_cenv0|
        apply AFresh_region_empty|apply fresh_set0|apply fresh_set0].
    + done.
    + set_solver.
    + intros x Hx _. apply elem_of_singleton in Hx as ->. done.
    + intros R. unfold a_remove. destruct (decide (R = Rb)) as [->|Hne]; [by rewrite lookup_delete|].
      rewrite lookup_delete_ne, lookup_singleton_ne by done. by rewrite lookup_empty.
    + apply set_eq. intros x. rewrite elem_of_filter. split; [set_solver|].
      intros [Hr Hx]. apply elem_of_singleton in Hx as ->. by destruct Hr.
  - exists tstR. split_and!; [done|exact Hst|]. simpl. split_and!; try done.
Qed.

Definition c7 : NodeAddr := [0; 0; 0; 1; 0; 0; 1; 0; 1].

Lemma consumes_L2 : Consumes tR c7 (lr L2).
Proof. split_and!; [eexists _, _, _, _; split; reflexivity|by_decide|by_decide]. Qed.

Lemma masks_Lb : Masks tR [] (lr Lb).
Proof.
  split_and!; [reflexivity|by_decide|by_decide|]. do 9 eexists. split_and!; [reflexivity|reflexivity|reflexivity|done].
Qed.

Example ex_consume_vs_mask :
  TValid DD [] tR ∧
  (* consumption: an actual T-DataConstructor at c₇ removes L₂^{R_b}, a chain location *)
  Consumes tR c7 (lr L2) ∧ rname_at tR c7 = Some NDataR ∧
  DataSub Node (lr Lb) 1 [L2; L3] (lr L2) ∧ lr L2 ≠ lr Lb ∧
  (* masking: the root T-LetRegion drops L_b^{R_b}, which no node consumes *)
  Masks tR [] (lr Lb) ∧ (∀ c, ¬ Consumes tR c (lr Lb)) ∧ ¬ Masks tR [] (lr L2) ∧
  (∀ p q x, Masks tR p x → Consumes tR q x → p ≠ q) ∧
  (* T-LetRegion's input U has nothing at R_b (its freshness premise) *)
  (∀ x, x ∈ ac_U Ωe → pos_region (loc_pos x) ≠ Rb).
Proof.
  pose proof valid_tR as Hv.
  destruct (Consumes_exact tR c7 (lr L2) Hv consumes_L2)
    as (s & τs & Ls & Ls' & Θ & G & A & N & U & K & l & args & τ & A' & N' & U' & Hs & Hl & _ & _ & Hsub & Hne).
  cbn in Hs. injection Hs as <-. cbn in Hl. injection Hl; intros; subst.
  split_and!; [exact Hv|exact consumes_L2|reflexivity|exact Hsub|exact Hne|exact masks_Lb| | |
    intros p q x; apply Masks_not_Consumes|].
  - apply Examples.ClaimMask.no_consumer_spec. reflexivity.
  - intros (_ & H & _). revert H. by_decide.
  - destruct (claim_removal_letregion (DD := DD) (FD := []) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv) as (_ & _ & H). exact H.
Qed.

(** ** 7. Consumable provenance through case branches (structural)

    [tC] is [Examples.TypingMore.tcase] ([case y of {Leaf → w; Node … → w}],
    clause-complete) with [L_Q^{R_Q}] added to every [U] by lem:weaken-u.
    At the [Node] clause's body output ([[2;0]]) [L_Q^{R_Q}] is present;
    [lem_claim_removal_at] traces it to the root's input [U], and
    [lem_claim_removal] holds at the root. No node of [tC] introduces a
    location, so the input alternative is the one that holds. *)

Definition tC : rtree TLabel := wk_tree (MkWk ∅ ∅ ∅ {[lq]}) tcase.

Lemma tC_ok : TValid DD [] tC ∧ ClauseComplete tC.
Proof.
  destruct (lem_weaken_u DD [] tcase Examples.TypingMore.Θg Gc ∅ ∅ ∅ ecase tw ∅ ∅ ∅ {[lq]} valid_tcase eq_refl)
    as (Hv & _ & Hcc & _).
  - intros l Hl. apply elem_of_singleton in Hl as ->. names_avoid.
  - intros l Hl. apply elem_of_singleton in Hl as ->. by_decide.
  - split; [exact Hv|]. apply Hcc. apply ex_case_two.
Qed.

Example ex_case_provenance :
  rname_at tC [] = Some NCaseR ∧ rname_at tC [2] = Some NPatternR ∧
  lq ∈ BU tC (MkBnd [2; 0] SOut) ∧
  (lq ∈ BU tC (MkBnd [] SIn) ∨ ∃ q, IntroAt tC q lq) ∧ lq ∈ BU tC (MkBnd [] SIn) ∧
  (∀ x, x ∈ BU tC (MkBnd [] SIn) → x ∉ BU tC (MkBnd [] SOut) → ∃ p, Consumes tC p x) ∧
  (∀ x, x ∈ BU tC (MkBnd [] SOut) → x ∈ BU tC (MkBnd [] SIn) ∨ ∃ p, IntroAt tC p x).
Proof.
  destruct tC_ok as [Hv Hcc].
  destruct (lem_claim_removal (DD := DD) (FD := []) tC Hv Hcc I) as [H1 H2].
  split_and!; [reflexivity|reflexivity|by_decide| |by_decide|exact H1|exact H2].
  apply (lem_claim_removal_at (DD := DD) (FD := []) tC Hv Hcc I [2; 0] SOut lq). by_decide.
Qed.

(** ** 8. Freshness from groundedness: names only in a constraint value or
    an allocation family (structural on a grounded static state)

    [C₈ = {L_k^{R_k} ↦ after(Tree@L_q^{R_k})}]: [L_q] occurs in [C₈] only
    inside the entry's value. [A₈ = {R_k ↦ const_Tree(L_a)}]: [L_a]
    occurs in [A₈] only as a value of the family (a function). The state
    is grounded in [e₈ = f [L_k^{R_k}, L_q^{R_k}, L_a^{R_k}] ()].
    [env_fresh_six]: a transition-fresh atom is in none of the six
    environments, values and families included; [lem_env_in_config]
    (contrapositive): [L_q] and [L_a] are not transition-fresh. *)

Notation Rk := (MkRegion 250).
Notation Lk := (MkAtom 250).
Notation Lq8 := (MkAtom 251).
Notation La8 := (MkAtom 252).
Notation lk := (MkLoc Lk (MkPos Rk [])).
Notation lq8 := (MkLoc Lq8 (MkPos Rk [])).
Notation la8 := (MkLoc La8 (MkPos Rk [])).

Definition C8 : CEnv := {[lk := LAfter (MkLTy Tree lq8)]}.
Definition A8 : AEnv := {[Rk := Started (fam_const DD Tree La8)]}.
Definition G8 : TyCtx := MkTyCtx ∅ ∅ C8.
Definition Ω8 : AlCtx := MkAlCtx A8 ∅ ∅.
Definition e8 : Expr := EApp (MkVar 250) [lk; lq8; la8] [].

Lemma grounded8 : Grounded G8 Ω8 ∅ e8 [].
Proof.
  intros a _ Hocc. apply elem_of_app. right. apply elem_of_app. left.
  assert (He : ∀ b, b ∈ [NAtom Lk; NRegion Rk; NAtom Lq8; NAtom La8] → b ∈ expr_names e8).
  { intros b Hb. set_unfold in Hb. destruct_or! Hb; subst; by_decide. }
  apply He. unfold G8, Ω8 in Hocc. destruct Hocc as [H|[H|[H|[H|[H|H]]]]]; cbn [tc_G tc_S tc_C ac_A ac_N ac_U] in H.
  - apply elem_of_tenv_names in H as (x & t & Hx & _). by rewrite lookup_empty in Hx.
  - apply elem_of_locset_names in H as (l & Hl & _). set_solver.
  - apply elem_of_cenv_names in H as (l & le & Hl & Hn). unfold C8 in Hl. apply lookup_singleton_Some in Hl as [<- <-].
    cbn in Hn. set_solver.
  - destruct H as (R & s & Hs & Ho). unfold A8 in Hs. apply lookup_singleton_Some in Hs as [<- <-].
    destruct Ho as [->|(π & L & Hf & ->)]; [set_solver|]. apply fam_const_Some in Hf as [-> _]. set_solver.
  - apply elem_of_locset_names in H as (l & Hl & _). set_solver.
  - apply elem_of_locset_names in H as (l & Hl & _). set_solver.
Qed.

Example ex_fresh_value_family :
  Grounded G8 Ω8 ∅ e8 [] ∧
  (* L_q only in a value of C, L_a only in a family of A *)
  (∀ k, is_Some (C8 !! k) → loc_atom k ≠ Lq8) ∧ NAtom Lq8 ∈ cenv_names C8 ∧
  AEnvOcc A8 (NAtom La8) ∧ (∀ R, is_Some (A8 !! R) → NRegion R ≠ NAtom La8) ∧
  (* a transition-fresh atom avoids all six environments *)
  FreshSix G8 Ω8 (NAtom (MkAtom 999)) ∧
  (* the value-only and family-only atoms are not transition-fresh *)
  ¬ FreshTr [] ∅ e8 [] (NAtom Lq8) ∧ ¬ FreshTr [] ∅ e8 [] (NAtom La8).
Proof.
  pose proof grounded8 as Hg.
  assert (HqC : NAtom Lq8 ∈ cenv_names C8).
  { apply elem_of_cenv_names. exists lk, (LAfter (MkLTy Tree lq8)). split; [apply lookup_singleton|]. right. cbn. set_solver. }
  assert (HaA : AEnvOcc A8 (NAtom La8)).
  { exists Rk, (Started (fam_const DD Tree La8)). split; [apply lookup_singleton|]. right.
    exists [], La8. split; [apply fam_const_Some; split; [done|constructor]|done]. }
  split_and!; [exact Hg| |exact HqC|exact HaA| | | |].
  - intros k [le Hk]. unfold C8 in Hk. apply lookup_singleton_Some in Hk as [<- _]. done.
  - intros R _. done.
  - apply (env_fresh_six G8 Ω8 [] ∅ e8 [] (NAtom (MkAtom 999)) Hg ltac:(discriminate)). unfold FreshTr, Fresh. by_decide.
  - intros Hf. exact (lem_env_in_config G8 Ω8 [] ∅ e8 [] (NAtom Lq8) Hg ltac:(discriminate) Hf ltac:(right; right; left; exact HqC)).
  - intros Hf. exact (lem_env_in_config G8 Ω8 [] ∅ e8 [] (NAtom La8) Hg ltac:(discriminate) Hf ltac:(do 3 right; left; exact HaA)).
Qed.

(** Avoidance is per name (predicate-only). [L_999^{R₅}] carries a
    transition-fresh atom and [tb]'s bound region [R₅]: it does not avoid
    [e_g], and it is not built from fresh names; its fresh part alone
    avoids [e_g] by [lem_env_in_config_avoids]. *)

Notation lmix := (MkLoc (MkAtom 999) (MkPos Rg5 [])).

Example ex_mixed_object :
  FreshTr [] ∅ eg [] (NAtom (MkAtom 999)) ∧ NRegion Rg5 ∈ expr_binders eg ∧
  ObjAvoids [NAtom (MkAtom 999)] eg ∧ ¬ ObjAvoids (loc_names lmix) eg ∧ ¬ AllFresh [] ∅ eg [] (loc_names lmix).
Proof.
  assert (Hf : FreshTr [] ∅ eg [] (NAtom (MkAtom 999))) by (unfold FreshTr, Fresh; by_decide).
  split_and!; [exact Hf|by_decide| | |].
  - apply (lem_env_in_config_avoids [] ∅ eg []). intros n Hn _. apply elem_of_list_singleton in Hn as ->. exact Hf.
  - apply (not_ObjAvoids _ _ (NRegion Rg5)); [by_decide|discriminate|by_decide].
  - intros H. pose proof (H (NRegion Rg5) ltac:(by_decide) ltac:(discriminate)) as Hr. revert Hr.
    unfold FreshTr, Fresh. by_decide.
Qed.

(** ** 9(b), 9(c). Focused failures of the [Σ] and [Θ] hypotheses
    (structural failures on [Examples.TypingMore.tscr], the T-Var node
    [y : Tree@L_y^{R_b}] with [L_y^{R_b} ∈ Σ])

    (b) [Q = {R_b}], [Θ₂ = Θ_T] less [R_b]: [Θ₂] agrees off [Q] and [Q]
    is not in the subject, but [Σ] holds [L_y^{R_b}] at [Q]: the masked
    T-Var node is invalid. At [Θ₂ = Θ_T] itself (no change inside [Q]) the
    masked node is still valid: the [Σ] hypothesis matters through T-Var's
    [Θ] lookup. (c) [Q = ∅], [Θ₂ = Θ_T[R_b ↦ P]]: disagreement off [Q] at
    the region the subject reads; the transformed node is invalid. *)

Notation ΘT := Examples.TypingMore.Θg.
Notation ly := (MkLoc (MkAtom 5) pR).

Lemma sq_tscr (Q : Region → Prop) `{∀ R, Decision (Q R)} Θ' :
  sq_tree Q Θ' tscr = leaf RVar (MkEJ Θ' Gc (o_mask Q Ωc) (EVal (VVar vy)) sc (o_mask Q Ωc)).
Proof. reflexivity. Qed.

Lemma tscr_TyAt (Q : Region → Prop) `{∀ R, Decision (Q R)} Θ' :
  TValid DD [] (sq_tree Q Θ' tscr) → TyAt DD Θ' (loc_pos ly) Tree.
Proof. rewrite sq_tscr. intros Hv. apply adequacy_Var in Hv as [Hr _]. unfold Gc in Hr. simpl in Hr. apply Hr. Qed.

Definition Qb : gset Region := {[Rb]}.

Example fail_sigma_at_Q :
  ly ∈ tc_S Gc ∧ pos_region (loc_pos ly) ∈ Qb ∧ (∀ R, R ∈ Qb → NRegion R ∉ expr_names (EVal (VVar vy))) ∧
  (∀ R, R ∉ Qb → delete Rb ΘT !! R = ΘT !! R) ∧
  ¬ TValid DD [] (sq_tree (λ R, R ∈ Qb) (delete Rb ΘT) tscr) ∧ TValid DD [] (sq_tree (λ R, R ∈ Qb) ΘT tscr).
Proof.
  split_and!.
  - unfold Gc, Σc. simpl. set_solver.
  - unfold Qb. set_solver.
  - intros R _. by_decide.
  - intros R HR. rewrite lookup_delete_ne; [done|]. intros E. apply HR. rewrite <-E. unfold Qb. set_solver.
  - intros Hv. apply tscr_TyAt in Hv as (τR & HΘ & _). simpl in HΘ. by rewrite lookup_delete in HΘ.
  - rewrite sq_tscr. apply adequacy_Var. split; [|done]. unfold Gc. simpl.
    split_and!; [reflexivity|unfold Σc; set_solver|tyat|reflexivity].
Qed.

Example fail_theta_off_Q :
  ¬ (∀ R, R ∉ (∅ : gset Region) → (<[Rb := P]> ΘT : Theta) !! R = ΘT !! R) ∧
  ¬ TValid DD [] (sq_tree (λ R, R ∈ (∅ : gset Region)) (<[Rb := P]> ΘT) tscr).
Proof.
  split.
  - intros H. specialize (H Rb ltac:(set_solver)). rewrite lookup_insert in H. discriminate H.
  - intros Hv. apply tscr_TyAt in Hv as (τR & HΘ & Ht). simpl in HΘ, Ht. rewrite lookup_insert in HΘ.
    injection HΘ as <-. assert (Hp : TypeAt DD P [] P) by constructor.
    pose proof (TypeAt_functional _ _ _ _ Ht Hp) as E. discriminate E.
Qed.
