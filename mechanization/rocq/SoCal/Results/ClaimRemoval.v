(** * Consumable-value removal (lem:claim-removal)

    lem:claim-removal's sentences, read at actual node addresses on top of
    the boundary sets of [Results.ClaimFlow] ([BU], [Consumes], [Masks],
    [IntroAt], [Gen_U_step]).
    - Rule level. Across an edge of [◁] a member of [U] is lost only at a
      T-DataConstructor's own edge or a T-LetRegion's body exit
      ([Gen_U_step], CORRESPONDENCE-HISTORY.md#reading-221).
      T-DataConstructor's subtraction is exactly its factored-field and
      chain locations ([claim_removal_data], [DataSub], [Consumes_exact]).
      T-LetRegion's output is its body's output less the members at its own
      region, each at that region's root ([claim_removal_letregion]). Only
      T-DataConstructor and T-App add, each its own location
      ([Gen_U_intro], [claim_removal_app]).
    - Masking is not consumption: [Masks] and [Consumes] are different
      edges ([Masks_not_Consumes]).
    - The consequences, in a clause-complete derivation of an expression or
      clause judgment ([lem_claim_removal], [lem_claim_removal_at]): a
      member of the root's input [U] missing from its output has a
      consuming T-DataConstructor at some address. T-LetRegion does not
      break this, because its freshness premise keeps its region off its
      input [U] (the third conjunct of [claim_removal_letregion]), so a member of the node's input
      missing from its output is missing from its body's output. And every
      member of [U] at any boundary is in the root's input or is the own
      location of some T-DataConstructor or T-App ([IntroAt]).
      Clause-completeness is used only at T-Case, whose output is a
      clause's. The rule-level sentences do not need it only because they
      are stated per edge: a T-Case with no clauses has no output edge, so
      its output [U] is unconstrained. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Decide Syntax Names Envs Results.Envs Traversal Deriv Results.Deriv
  Chains Typing Results.Typing Coherent Results.Coherent Results.AllocDomain Results.OutputAtoms Flow
  Results.Flow Results.Nursery Results.ClaimFlow.

(** ** Rule level *)

(** T-DataConstructor's where-clause subtraction at destination [l]: the
    factored-field locations [L^{ρ.(K,j)}], [1 ≤ j ≤ m], and the chain
    locations [L'_t^ρ]. *)
Definition DataSub (K : Con) (l : Loc) (m : nat) (Ls' : list Atom) (x : Loc) : Prop :=
  (∃ jj, 1 ≤ jj ∧ jj ≤ m ∧ x = MkLoc (loc_atom l) (pos_extend (loc_pos l) [MkKey K jj])) ∨
  (∃ a, a ∈ Ls' ∧ x = MkLoc a (loc_pos l)).

#[local] Instance DataSub_dec K l m Ls' x : Decision (DataSub K l m Ls' x).
Proof.
  destruct (decide (Exists (λ jj, x = MkLoc (loc_atom l) (pos_extend (loc_pos l) [MkKey K jj])) (seq 1 m)))
    as [H1|H1].
  - left. left. apply Exists_exists in H1 as (jj & Hjj & ->). apply elem_of_list_In, in_seq in Hjj.
    exists jj. split_and!; [lia|lia|done].
  - destruct (decide (Exists (λ a, x = MkLoc a (loc_pos l)) Ls')) as [H2|H2].
    + left. right. apply Exists_exists in H2 as (a & Ha & ->). by exists a.
    + right. intros [(jj & Hj1 & Hj2 & ->)|(a & Ha & ->)].
      * apply H1, Exists_exists. exists jj. split; [|done]. apply elem_of_list_In, in_seq. lia.
      * apply H2, Exists_exists. by exists a.
Defined.

Section rules.
  Context {DD : Decls} {FD : list FunDecl}.

  (** T-DataConstructor: the output [U] is the input less exactly [DataSub],
      with the destination added. *)
  Theorem claim_removal_data τs Ls Ls' Θ G A N U K l args t A' N' U' ks :
    TValid DD FD (RNode (MkTLabel (RData τs Ls Ls') (JExp (MkEJ Θ G (MkAlCtx A N U) (EData K l args) t
      (MkAlCtx A' N' U')))) ks) →
    ∀ x, x ∈ U' ↔ (x ∈ U ∧ ¬ DataSub K l (num_factored τs (lty_ty t)) Ls' x) ∨ x = l.
  Proof.
    intros Hv x. apply adequacy_Data in Hv as (Hr & _). destruct G as [Γ Σ C]. unfold Rule_Data in Hr. simpl in Hr.
    destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HU).
    rewrite HU. split.
    - intros [(Hx & Hf & Hc)| ->]; [left|by right]. split; [done|].
      intros [(jj & H1 & H2 & ->)|(a & Ha & ->)]; [by apply (Hf jj)|by apply (Hc a)].
    - intros [(Hx & Hn)| ->]; [left|by right]. split_and!; [done| |].
      + intros jj H1 H2 ->. apply Hn. left. by exists jj.
      + intros a Ha ->. apply Hn. right. by exists a.
  Qed.

  (** T-App: the output [U] is the input with the call's output added. *)
  Theorem claim_removal_app ts xs ef Θ G A N U f locs args t A' N' U' ks :
    TValid DD FD (RNode (MkTLabel (RApp ts xs ef) (JExp (MkEJ Θ G (MkAlCtx A N U) (EApp f locs args) t
      (MkAlCtx A' N' U')))) ks) →
    U' = U ∪ {[lty_loc t]}.
  Proof.
    intros Hv. apply adequacy_App in Hv as (Hr & _). destruct G as [Γ Σ C]. simpl in Hr.
    by destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ->).
  Qed.

  (** T-LetRegion: its output [U] is its body's output [U₂] less the members
      at its region [R], each of which stands at [R.ε]; its input [U] has
      no member at [R] (its freshness premise). *)
  Theorem claim_removal_letregion A2 U2 Θ G A N U R τa e t A' N' U' k :
    TValid DD FD (RNode (MkTLabel (RLetRegion A2 U2) (JExp (MkEJ Θ G (MkAlCtx A N U) (ELetRegion R τa e) t
      (MkAlCtx A' N' U')))) [k]) →
    (∀ x, x ∈ U' ↔ x ∈ U2 ∧ pos_region (loc_pos x) ≠ R) ∧
    (∀ x, x ∈ U2 → pos_region (loc_pos x) = R → loc_pos x = MkPos R []) ∧
    (∀ x, x ∈ U → pos_region (loc_pos x) ≠ R).
  Proof.
    intros Hv. apply adequacy_LetRegion in Hv as (Hr & _). simpl in Hr.
    destruct Hr as (_ & HF & _ & _ & H5 & _ & H7). split_and!.
    - intros x. rewrite H7, elem_of_filter. tauto.
    - intros [a [r π]] Hx Hr. simpl in *. subst r. pose proof (H5 _ Hx eq_refl) as Hp. simpl in Hp. by subst.
    - intros x Hx Heq. destruct HF as (_ & _ & _ & _ & _ & HU). apply HU.
      apply elem_of_locset_names. exists x. split; [done|]. rewrite <-Heq. unfold loc_names, pos_names. set_solver.
  Qed.
End rules.

(** ** Edges *)

Section edges.
  Context {DD : Decls} {FD : list FunDecl}.

  (** A consumer's lost member is in its where-clause subtraction, and is
      not its destination. *)
  Theorem Consumes_exact t p x :
    TValid DD FD t → Consumes t p x →
    ∃ s τs Ls Ls' Θ G A N U K l args τ A' N' U',
      subtree_at t p = Some s ∧
      rlabel s = MkTLabel (RData τs Ls Ls') (JExp (MkEJ Θ G (MkAlCtx A N U) (EData K l args) τ (MkAlCtx A' N' U'))) ∧
      x ∈ U ∧ x ∉ U' ∧ DataSub K l (num_factored τs (lty_ty τ)) Ls' x ∧ x ≠ l.
  Proof.
    intros Hv ((s & τs1 & Ls1 & Ls1' & Hs & Hr) & Hin & Hout).
    pose proof (TValid_subtree _ _ _ Hv Hs) as Hvs. destruct s as [lab ks]. simpl in Hr.
    shapes Hvs; simpl in Hr; try discriminate.
    injection Hr as E1 E2 E3. subst τs1 Ls1 Ls1'. destruct Ω0 as [A N U], Ω1 as [A' N' U'].
    rewrite (BU_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hin. rewrite (BU_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hout.
    simpl in Hin, Hout. pose proof (claim_removal_data _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hvs x) as HU.
    eexists _, τs, Ls, Ls', Θ0, G0, A, N, U, K, l, args, t0, A', N', U'. split_and!; [exact Hs|reflexivity|done|done| |].
    - destruct (decide (DataSub K l (num_factored τs (lty_ty t0)) Ls' x)) as [?|Hn]; [done|].
      exfalso. apply Hout, HU. by left.
    - intros ->. apply Hout, HU. by right.
  Qed.

  (** Masking and consumption are different edges: a masking edge leaves a
      T-LetRegion's body; a consuming one is a T-DataConstructor's own. *)
  Lemma Masks_not_Consumes t p q x : Masks t p x → Consumes t q x → p ≠ q.
  Proof.
    intros (Hr & _) ((s & τs & Ls & Ls' & Hs & Hl) & _) ->. unfold rname_at, label_at in Hr. rewrite Hs in Hr.
    simpl in Hr. rewrite Hl in Hr. discriminate.
  Qed.

  (** Across an edge, a member enters [U] only at a T-DataConstructor's or a
      T-App's own edge, and it is that rule's own location. *)
  Theorem Gen_U_intro t b1 b2 x :
    TValid DD FD t → Gen t b1 b2 → x ∉ BU t b1 → x ∈ BU t b2 →
    ∃ p, b1 = MkBnd p SIn ∧ b2 = MkBnd p SOut ∧ IntroAt t p x.
  Proof.
    intros Hv Hg Hx Hx'.
    destruct Hg as [p r Hr Hos Hb|p r Hr Hbr Hb Hb0|p r Hr Hbr Hb Hb0|p Hr Hb Hb0|p Hr Hb0 Hb1|p Hr Hb Hb1
      |p i Hr Hi Hb Hbi|p i Hr Hi Hb Hbi];
      destruct (rname_at_Some _ _ _ Hr) as (s & Hs & Hrn); pose proof (TValid_subtree _ _ _ Hv Hs) as Hvs.
    - (* a one-step node *)
      exists p. split_and!; [done|done|]. destruct s as [lab ks].
      shapes Hvs; simpl in Hrn; subst r; try (kill_rule Hos).
      + exfalso. destruct j as [Θ0 [Γ Σ C] [A N U] e t0 [A' N' U']]. apply adequacy_Var in Hvs as [Hrl _].
        destruct e as [[z|l]| | | | | |]; try done. destruct Hrl as (_ & _ & _ & (_ & _ & HU)). simpl in HU.
        rewrite (BU_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx. rewrite (BU_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'.
        simpl in *. by subst.
      + exfalso. destruct j as [Θ0 [Γ Σ C] [A N U] e t0 [A' N' U']]. apply adequacy_ConcLoc in Hvs as [Hrl _].
        destruct e as [[z|l]| | | | | |]; try done. destruct Hrl as (_ & _ & _ & (_ & _ & HU)). simpl in HU.
        rewrite (BU_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx. rewrite (BU_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'.
        simpl in *. by subst.
      + destruct Ω0 as [A N U], Ω1 as [A' N' U']. pose proof (claim_removal_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hvs) as HU.
        rewrite (BU_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx. rewrite (BU_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'.
        simpl in *. subst U'. apply elem_of_union in Hx' as [?|Hx']; [done|]. apply elem_of_singleton in Hx' as ->.
        exists (MkTLabel (RApp ts xs ef) (JExp (MkEJ Θ0 G0 (MkAlCtx A N U) (EApp fn locs args) t0 (MkAlCtx A' N' (U ∪ {[lty_loc t0]}))))).
        eexists. split_and!; [unfold label_at; by rewrite Hs|done|done|right; by do 3 eexists].
      + destruct Ω0 as [A N U], Ω1 as [A' N' U']. pose proof (claim_removal_data _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hvs x) as HU.
        rewrite (BU_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx. rewrite (BU_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'.
        simpl in *. apply HU in Hx' as [[? _]| ->]; [done|].
        pose proof Hvs as Hv2. apply adequacy_Data in Hv2 as (Hrl & _). destruct G0 as [Γ Σ C]. unfold Rule_Data in Hrl.
        simpl in Hrl. destruct Hrl as (Hl & _).
        eexists _, _. split_and!; [unfold label_at; by rewrite Hs|done|exact Hl|left; by do 3 eexists].
    - (* into a body: the input [U] is the node's *)
      exfalso. destruct s as [lab ks]. shapes Hvs; simpl in Hrn; subst r; try (kill_rule Hbr).
      all: first [apply adequacy_Pattern in Hvs as (_ & k & -> & _ & Hp) | apply adequacy_Start in Hvs as (_ & k & -> & _ & Hp)
        | apply adequacy_Tags in Hvs as (_ & k & -> & _ & Hp) | apply adequacy_Field in Hvs as (_ & k & -> & _ & Hp)
        | apply adequacy_After in Hvs as (_ & k & -> & _ & Hp) | apply adequacy_LetRegion in Hvs as (_ & k & -> & _ & Hp)].
      all: first [apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & _ & HUk & _)
        | apply PatPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & _ & HUk & _)].
      all: rewrite (BU_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx;
        rewrite (BU_child t p _ 0 k SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx'; simpl in *; by subst.
    - (* out of a body: the node's output [U] is the body's, or a subset *)
      exfalso. destruct s as [lab ks]. shapes Hvs; simpl in Hrn; subst r; try (kill_rule Hbr).
      6: { destruct Ω1 as [A' N' U']. pose proof Hvs as Hv2. apply adequacy_LetRegion in Hvs as (_ & k & -> & _ & Hp).
        apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & _ & _ & (_ & _ & HU2)).
        destruct (claim_removal_letregion _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv2) as (HU & _).
        rewrite (BU_child t p _ 0 k SOut _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx.
        rewrite (BU_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'. simpl in *. apply HU in Hx' as [Hx' _].
        apply Hx. by rewrite HU2. }
      all: first [apply adequacy_Pattern in Hvs as (_ & k & -> & _ & Hp) | apply adequacy_Start in Hvs as (_ & k & -> & _ & Hp)
        | apply adequacy_Tags in Hvs as (_ & k & -> & _ & Hp) | apply adequacy_Field in Hvs as (_ & k & -> & _ & Hp)
        | apply adequacy_After in Hvs as (_ & k & -> & _ & Hp)].
      all: first [apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & _ & _ & HOk)
        | apply PatPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & _ & _ & HOk)].
      all: rewrite (BU_child t p _ 0 k SOut _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx;
        rewrite (BU_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'; simpl in *; apply Hx; by rewrite <-(AlCtxEq_U _ _ HOk).
    - exfalso. destruct s as [lab ks]. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Let in Hvs as (k0 & k1 & -> & _ & _ & H0 & _).
      apply ExpPrem_inv in H0 as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & _ & HUk & _).
      rewrite (BU_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx.
      rewrite (BU_child t p _ 0 k0 SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx'. simpl in *. by subst.
    - exfalso. destruct s as [lab ks]. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Let in Hvs as (k0 & k1 & -> & _ & _ & H0 & H1).
      apply ExpPrem_inv in H0 as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & _ & _ & HO0).
      apply ExpPrem_inv in H1 as (Gk1 & Ak1 & Nk1 & Uk1 & Ok1 & Hc1 & _ & _ & _ & HU1 & _).
      rewrite (BU_child t p _ 0 k0 SOut _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx.
      rewrite (BU_child t p _ 1 k1 SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc1)) in Hx'. simpl in *.
      apply Hx. by rewrite <-(AlCtxEq_U _ _ HO0), HU1.
    - exfalso. destruct s as [lab ks]. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Let in Hvs as (k0 & k1 & -> & _ & _ & _ & H1).
      apply ExpPrem_inv in H1 as (Gk1 & Ak1 & Nk1 & Uk1 & Ok1 & Hc1 & _ & _ & _ & _ & HO1).
      rewrite (BU_child t p _ 1 k1 SOut _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc1)) in Hx.
      rewrite (BU_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'. simpl in *. apply Hx. by rewrite <-(AlCtxEq_U _ _ HO1).
    - exfalso. destruct s as [lab ks]. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Case in Hvs as (_ & Hlen & _ & Hks).
      destruct (child_of_HasBnd t p i Hbi) as (s' & k & Hs' & Hk). rewrite Hs in Hs'. injection Hs' as <-. simpl in Hk.
      destruct i as [|i]; [lia|].
      destruct (lookup_lt_is_Some_2 pats i) as [pt Hpt]; [apply lookup_lt_Some in Hk; lia|].
      destruct (Hks i pt k Hpt Hk) as (_ & Hp).
      apply PatPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & _ & HUk & _).
      rewrite (BU_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx.
      rewrite (BU_child t p _ (S i) k SIn _ _ _ _ _ Hs Hk ltac:(by rewrite Hc)) in Hx'. simpl in *. by subst.
    - exfalso. destruct s as [lab ks]. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Case in Hvs as (_ & Hlen & _ & Hks).
      destruct (child_of_HasBnd t p i Hbi) as (s' & k & Hs' & Hk). rewrite Hs in Hs'. injection Hs' as <-. simpl in Hk.
      destruct i as [|i]; [lia|].
      destruct (lookup_lt_is_Some_2 pats i) as [pt Hpt]; [apply lookup_lt_Some in Hk; lia|].
      destruct (Hks i pt k Hpt Hk) as (_ & Hp).
      apply PatPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & _ & _ & HOk).
      rewrite (BU_child t p _ (S i) k SOut _ _ _ _ _ Hs Hk ltac:(by rewrite Hc)) in Hx.
      rewrite (BU_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'. simpl in *. apply Hx. by rewrite <-(AlCtxEq_U _ _ HOk).
  Qed.
End edges.

(** ** The consequences *)

Lemma BU_cons lab ks i k p sd : ks !! i = Some k → BU (RNode lab ks) (MkBnd (i :: p) sd) = BU k (MkBnd p sd).
Proof. intros Hk. unfold BU, nodeJ, label_at. simpl. by rewrite Hk. Qed.

Lemma Consumes_cons lab ks i k p x : ks !! i = Some k → Consumes k p x → Consumes (RNode lab ks) (i :: p) x.
Proof.
  intros Hk ((s & τs & Ls & Ls' & Hs & Hr) & Hin & Hout). unfold Consumes. rewrite !(BU_cons lab ks i k) by done.
  split_and!; [|done|done]. exists s, τs, Ls, Ls'. simpl. by rewrite Hk.
Qed.

Lemma IntroAt_cons lab ks i k p x : ks !! i = Some k → IntroAt k p x → IntroAt (RNode lab ks) (i :: p) x.
Proof. intros Hk (lab' & j & Hl & Hrest). exists lab', j. unfold label_at in *. simpl. rewrite Hk. simpl. by split. Qed.

Lemma BU_node lab ks sd :
  BU (RNode lab ks) (MkBnd [] sd) =
    match JStat (lconcl lab) with Some (_, _, Ω, _, Ω') => ac_U (side_ctx sd Ω Ω') | None => ∅ end.
Proof. done. Qed.

Lemma BU_root t Θ G Ω τ Ω' : JStat (tconcl t) = Some (Θ, G, Ω, τ, Ω') → ∀ sd, BU t (MkBnd [] sd) = ac_U (side_ctx sd Ω Ω').
Proof. intros Hj sd. eapply (BU_at t [] t); [apply subtree_at_root|exact Hj]. Qed.

(** The two consequences at a root. *)
Definition ClaimRem (t : rtree TLabel) : Prop :=
  (∀ x, x ∈ BU t (MkBnd [] SIn) → x ∉ BU t (MkBnd [] SOut) → ∃ p, Consumes t p x) ∧
  (∀ x, x ∈ BU t (MkBnd [] SOut) → x ∈ BU t (MkBnd [] SIn) ∨ ∃ p, IntroAt t p x).

Section consequences.
  Context {DD : Decls} {FD : list FunDecl}.

  (** One child carrying the node's input [U] to its own output [U],
      which is the node's. *)
  Lemma ClaimRem_pass lab ks k :
    ks = [k] → BU k (MkBnd [] SIn) = BU (RNode lab ks) (MkBnd [] SIn) →
    BU k (MkBnd [] SOut) = BU (RNode lab ks) (MkBnd [] SOut) → ClaimRem k → ClaimRem (RNode lab ks).
  Proof.
    intros -> Hi Ho [H1 H2]. split.
    - intros x Hx Hx'. rewrite <-Hi in Hx. rewrite <-Ho in Hx'. destruct (H1 x Hx Hx') as [p Hp].
      exists (0 :: p). by apply (Consumes_cons _ _ 0 k).
    - intros x Hx. rewrite <-Ho in Hx. destruct (H2 x Hx) as [Hy|(p & Hp)]; [left; by rewrite <-Hi|].
      right. exists (0 :: p). by apply (IntroAt_cons _ _ 0 k).
  Qed.

  Lemma JStat_ExpPrem Θ PG PA PN PU e t PO c :
    ExpPrem Θ PG PA PN PU e t PO c → ∃ G A N U O, JStat c = Some (Θ, G, MkAlCtx A N U, t, O) ∧ PA A ∧ PN N ∧ PU U ∧ PO O.
  Proof.
    intros Hp. apply ExpPrem_inv in Hp as (G & A & N & U & O & -> & _ & HA & HN & HU & HO). by exists G, A, N, U, O.
  Qed.

  Lemma JStat_PatPrem Θ s PG PA PN PU p t PO c :
    PatPrem Θ s PG PA PN PU p t PO c → ∃ G A N U O, JStat c = Some (Θ, G, MkAlCtx A N U, t, O) ∧ PA A ∧ PN N ∧ PU U ∧ PO O.
  Proof.
    intros Hp. apply PatPrem_inv in Hp as (G & A & N & U & O & -> & _ & HA & HN & HU & HO). by exists G, A, N, U, O.
  Qed.

  Lemma IsExpOrPat_JStat J Θ G Ω τ Ω' : JStat J = Some (Θ, G, Ω, τ, Ω') → IsExpOrPat J.
  Proof. by destruct J. Qed.

  (** lem:claim-removal's two consequences, by induction on the derivation,
      at both judgment forms. *)
  Theorem claim_rem t : TValid DD FD t → ClauseComplete t → IsExpOrPat (tconcl t) → ClaimRem t.
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc HE.
    assert (IHk : ∀ i k, ks !! i = Some k → TValid DD FD k → IsExpOrPat (tconcl k) → ClaimRem k).
    { intros i k Hk Hvk. pose proof Hcc as Hcc'. apply ClauseComplete_node in Hcc' as [_ Hcck].
      rewrite Forall_forall in IH, Hcck. apply IH; [by eapply elem_of_list_lookup_2|done|].
      apply Hcck. by eapply elem_of_list_lookup_2. }
    assert (Hccr : ∀ n, case_clauses lab = Some n → 1 ≤ n) by (apply ClauseComplete_node in Hcc; apply Hcc).
    assert (Hvc : ∀ i k, ks !! i = Some k → TValid DD FD k).
    { intros i k Hk. by apply (TValid_child (DD := DD) (FD := FD) lab ks i k Hv Hk). }
    pose proof Hv as Hvs. shapes Hvs; cbn [tconcl rlabel lconcl] in HE; try done.
    - (* T-Var *)
      destruct j as [Θ0 [Γ Σ C] [A N U] e t0 [A' N' U']]. apply adequacy_Var in Hv as [Hr ->].
      destruct e as [[z|l]| | | | | |]; try done. destruct Hr as (_ & _ & _ & (_ & _ & HU)). simpl in HU. subst.
      split; [intros x Hx Hx'; exfalso; apply Hx'; rewrite BU_node in Hx |- *; simpl in *; done|].
      intros x Hx. left. rewrite BU_node in Hx |- *. simpl in *. done.
    - (* T-Concrete-Loc *)
      destruct j as [Θ0 [Γ Σ C] [A N U] e t0 [A' N' U']]. apply adequacy_ConcLoc in Hv as [Hr ->].
      destruct e as [[z|l]| | | | | |]; try done. destruct Hr as (_ & _ & _ & (_ & _ & HU)). simpl in HU. subst.
      split; [intros x Hx Hx'; exfalso; apply Hx'; rewrite BU_node in Hx |- *; simpl in *; done|].
      intros x Hx. left. rewrite BU_node in Hx |- *. simpl in *. done.
    - (* T-App *)
      destruct Ω0 as [A N U], Ω1 as [A' N' U']. pose proof (claim_removal_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hvs) as HU.
      split.
      + intros x Hx Hx'. exfalso. apply Hx'. rewrite BU_node in Hx |- *. simpl in *.
        rewrite HU. set_solver.
      + intros x Hx. rewrite BU_node in Hx |- *. simpl in *. rewrite HU in Hx.
        apply elem_of_union in Hx as [?|Hx]; [by left|]. apply elem_of_singleton in Hx as ->. right. exists [].
        eexists _, _. split_and!; [done|done|done|right; by do 3 eexists].
    - (* T-DataConstructor *)
      destruct Ω0 as [A N U], Ω1 as [A' N' U']. split.
      + intros x Hx Hx'. exists []. split; [|done]. by exists (RNode (MkTLabel (RData τs Ls Ls')
          (JExp (MkEJ Θ0 G0 (MkAlCtx A N U) (EData K l args) t0 (MkAlCtx A' N' U')))) ks), τs, Ls, Ls'.
      + intros x Hx. rewrite BU_node in Hx |- *. simpl in *.
        apply (claim_removal_data _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hvs x) in Hx as [[? _]| ->]; [by left|].
        right. exists []. pose proof Hvs as Hv2. apply adequacy_Data in Hv2 as (Hrl & _). destruct G0 as [Γ Σ C].
        unfold Rule_Data in Hrl. simpl in Hrl. destruct Hrl as (Hl & _).
        eexists _, _. split_and!; [done|done|exact Hl|left; by do 3 eexists].
    - (* T-Let *)
      apply adequacy_Let in Hvs as (k0 & k1 & -> & Hv0 & Hv1 & H0 & H1).
      destruct (JStat_ExpPrem _ _ _ _ _ _ _ _ _ H0) as (G0' & A0 & N0 & U0 & O0 & Hj0 & _ & _ & HU0 & HO0).
      destruct (JStat_ExpPrem _ _ _ _ _ _ _ _ _ H1) as (G1 & A1 & N1 & U1 & O1 & Hj1 & _ & _ & HU1 & HO1).
      destruct (IHk 0 k0 eq_refl Hv0 (IsExpOrPat_JStat _ _ _ _ _ _ Hj0)) as [C0 I0].
      destruct (IHk 1 k1 eq_refl Hv1 (IsExpOrPat_JStat _ _ _ _ _ _ Hj1)) as [C1 I1].
      rewrite !(BU_root _ _ _ _ _ _ Hj0) in C0, I0. rewrite !(BU_root _ _ _ _ _ _ Hj1) in C1, I1. simpl in *.
      rewrite <-(AlCtxEq_U _ _ HO0) in C0, I0. rewrite <-(AlCtxEq_U _ _ HO1) in C1, I1. subst U0 U1.
      split.
      + intros x Hx Hx'. rewrite BU_node in Hx, Hx'. simpl in Hx, Hx'.
        destruct (decide (x ∈ ac_U mid)) as [Hm|Hm].
        * destruct (C1 x Hm Hx') as [p Hp]. exists (1 :: p). by apply (Consumes_cons _ _ 1 k1).
        * destruct (C0 x Hx Hm) as [p Hp]. exists (0 :: p). by apply (Consumes_cons _ _ 0 k0).
      + intros x Hx. rewrite BU_node in Hx |- *. simpl in *.
        destruct (I1 x Hx) as [Hm|(p & Hp)]; [|right; exists (1 :: p); by apply (IntroAt_cons _ _ 1 k1)].
        destruct (I0 x Hm) as [?|(p & Hp)]; [by left|right; exists (0 :: p); by apply (IntroAt_cons _ _ 0 k0)].
    - (* T-Pattern *)
      apply adequacy_Pattern in Hvs as (_ & k & -> & Hvk & Hp).
      destruct (JStat_ExpPrem _ _ _ _ _ _ _ _ _ Hp) as (Gk & Ak & Nk & Uk & Ok & Hj & _ & _ & HUk & HOk).
      apply (ClaimRem_pass _ _ k); [done| | |by apply (IHk 0 k eq_refl Hvk (IsExpOrPat_JStat _ _ _ _ _ _ Hj))];
        rewrite !(BU_root _ _ _ _ _ _ Hj), BU_node; simpl; [done|by rewrite (AlCtxEq_U _ _ HOk)].
    - (* T-Case: a clause's own input and output *)
      apply adequacy_Case in Hvs as (_ & Hlen & _ & Hks).
      assert (Hn : 1 ≤ length pats) by (apply Hccr; done).
      destruct pats as [|pt pats']; [simpl in Hn; lia|].
      destruct (lookup_lt_is_Some_2 ks 1) as [k Hk]; [rewrite Hlen; simpl; lia|].
      destruct (Hks 0 pt k eq_refl Hk) as (Hvk & Hp).
      destruct (JStat_PatPrem _ _ _ _ _ _ _ _ _ _ Hp) as (Gk & Ak & Nk & Uk & Ok & Hj & _ & _ & HUk & HOk).
      destruct (IHk 1 k Hk Hvk (IsExpOrPat_JStat _ _ _ _ _ _ Hj)) as [C1 I1].
      rewrite !(BU_root _ _ _ _ _ _ Hj) in C1, I1. simpl in C1, I1. rewrite <-(AlCtxEq_U _ _ HOk) in C1, I1. subst Uk.
      split.
      + intros x Hx Hx'. rewrite BU_node in Hx, Hx'. simpl in Hx, Hx'. destruct (C1 x Hx Hx') as [p Hp'].
        exists (1 :: p). by apply (Consumes_cons _ _ 1 k).
      + intros x Hx. rewrite BU_node in Hx |- *. simpl in Hx |- *.
        destruct (I1 x Hx) as [?|(p & Hp')]; [by left|right; exists (1 :: p); by apply (IntroAt_cons _ _ 1 k)].
    - (* T-LetLoc-Start *)
      apply adequacy_Start in Hvs as (_ & k & -> & Hvk & Hp).
      destruct (JStat_ExpPrem _ _ _ _ _ _ _ _ _ Hp) as (Gk & Ak & Nk & Uk & Ok & Hj & _ & _ & HUk & HOk).
      apply (ClaimRem_pass _ _ k); [done| | |by apply (IHk 0 k eq_refl Hvk (IsExpOrPat_JStat _ _ _ _ _ _ Hj))];
        rewrite !(BU_root _ _ _ _ _ _ Hj), BU_node; simpl; [done|by rewrite (AlCtxEq_U _ _ HOk)].
    - (* T-LetLoc-Advance-Tags *)
      apply adequacy_Tags in Hvs as (_ & k & -> & Hvk & Hp).
      destruct (JStat_ExpPrem _ _ _ _ _ _ _ _ _ Hp) as (Gk & Ak & Nk & Uk & Ok & Hj & _ & _ & HUk & HOk).
      apply (ClaimRem_pass _ _ k); [done| | |by apply (IHk 0 k eq_refl Hvk (IsExpOrPat_JStat _ _ _ _ _ _ Hj))];
        rewrite !(BU_root _ _ _ _ _ _ Hj), BU_node; simpl; [done|by rewrite (AlCtxEq_U _ _ HOk)].
    - (* T-LetLoc-Advance-Field *)
      apply adequacy_Field in Hvs as (_ & k & -> & Hvk & Hp).
      destruct (JStat_ExpPrem _ _ _ _ _ _ _ _ _ Hp) as (Gk & Ak & Nk & Uk & Ok & Hj & _ & _ & HUk & HOk).
      apply (ClaimRem_pass _ _ k); [done| | |by apply (IHk 0 k eq_refl Hvk (IsExpOrPat_JStat _ _ _ _ _ _ Hj))];
        rewrite !(BU_root _ _ _ _ _ _ Hj), BU_node; simpl; [done|by rewrite (AlCtxEq_U _ _ HOk)].
    - (* T-LetLoc-After *)
      apply adequacy_After in Hvs as (_ & k & -> & Hvk & Hp).
      destruct (JStat_ExpPrem _ _ _ _ _ _ _ _ _ Hp) as (Gk & Ak & Nk & Uk & Ok & Hj & _ & _ & HUk & HOk).
      apply (ClaimRem_pass _ _ k); [done| | |by apply (IHk 0 k eq_refl Hvk (IsExpOrPat_JStat _ _ _ _ _ _ Hj))];
        rewrite !(BU_root _ _ _ _ _ _ Hj), BU_node; simpl; [done|by rewrite (AlCtxEq_U _ _ HOk)].
    - (* T-LetRegion: masked members are off the input *)
      destruct Ω1 as [A' N' U']. pose proof Hvs as Hv2.
      apply adequacy_LetRegion in Hvs as (_ & k & -> & Hvk & Hp).
      destruct (claim_removal_letregion _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv2) as (HU & _ & Hoff).
      destruct (JStat_ExpPrem _ _ _ _ _ _ _ _ _ Hp) as (Gk & Ak & Nk & Uk & Ok & Hj & _ & _ & HUk & (_ & _ & HU2)).
      destruct (IHk 0 k eq_refl Hvk (IsExpOrPat_JStat _ _ _ _ _ _ Hj)) as [C0 I0].
      rewrite !(BU_root _ _ _ _ _ _ Hj) in C0, I0. simpl in C0, I0. subst Uk. rewrite HU2 in C0, I0.
      split.
      + intros x Hx Hx'. rewrite BU_node in Hx, Hx'. simpl in Hx, Hx'.
        assert (Hx2 : x ∉ U2) by (intros H2; apply Hx', HU; split; [done|by apply Hoff]).
        destruct (C0 x Hx Hx2) as [p Hp']. exists (0 :: p). by apply (Consumes_cons _ _ 0 k).
      + intros x Hx. rewrite BU_node in Hx |- *. simpl in *. apply HU in Hx as [Hx _].
        destruct (I0 x Hx) as [?|(p & Hp')]; [by left|right; exists (0 :: p); by apply (IntroAt_cons _ _ 0 k)].
  Qed.

  (** lem:claim-removal: in a clause-complete derivation of an expression or
      clause judgment, a member of the input [U] missing from the output has
      a consuming T-DataConstructor at an actual address; and a member of
      the output [U] is in the input or introduced at an actual address. *)
  Theorem lem_claim_removal t :
    TValid DD FD t → ClauseComplete t → IsExpOrPat (tconcl t) →
    (∀ x, x ∈ BU t (MkBnd [] SIn) → x ∉ BU t (MkBnd [] SOut) → ∃ p, Consumes t p x) ∧
    (∀ x, x ∈ BU t (MkBnd [] SOut) → x ∈ BU t (MkBnd [] SIn) ∨ ∃ p, IntroAt t p x).
  Proof. apply claim_rem. Qed.


  (** A child's input [U] is its parent's input [U], or, at T-Let's second
      premise, the first premise's output [U]. *)
  Lemma child_in_U lab ks i k :
    TValid DD FD (RNode lab ks) → ClauseComplete (RNode lab ks) → IsExpOrPat (lconcl lab) →
    ks !! i = Some k → IsExpOrPat (tconcl k) ∧ ∀ x, x ∈ BU k (MkBnd [] SIn) →
    x ∈ BU (RNode lab ks) (MkBnd [] SIn) ∨ ∃ q, IntroAt (RNode lab ks) q x.
  Proof.
    intros Hv Hcc HE Hk. pose proof Hv as Hvs.
    assert (Hcck : ∀ j k', ks !! j = Some k' → ClauseComplete k').
    { intros j k' Hk'. apply ClauseComplete_node in Hcc as [_ Hcc]. rewrite Forall_forall in Hcc.
      apply Hcc. by eapply elem_of_list_lookup_2. }
    shapes Hvs; cbn [lconcl] in HE |- *; try done.
    - apply adequacy_Var in Hv as [_ ->]. by destruct i.
    - apply adequacy_ConcLoc in Hv as [_ ->]. by destruct i.
    - apply adequacy_App in Hv as (_ & Hlen & Hks). destruct (lookup_lt_is_Some_2 args i) as [v Hvi].
      { rewrite <-Hlen. by eapply lookup_lt_Some. }
      destruct (Hks i v k Hvi Hk) as (_ & a & l' & _ & _ & Hp).
      destruct (JStat_ExpPrem _ _ _ _ _ _ _ _ _ Hp) as (G & A & N & U & O & Hj & _ & _ & HU & _).
      split; [by eapply IsExpOrPat_JStat|]. intros x Hx.
      rewrite (BU_root _ _ _ _ _ _ Hj) in Hx. simpl in *. subst U. left; rewrite BU_node; by simpl.
    - apply adequacy_Data in Hv as (_ & Hlen & Hks). destruct (lookup_lt_is_Some_2 args i) as [v Hvi].
      { rewrite <-Hlen. by eapply lookup_lt_Some. }
      destruct (Hks i v k Hvi Hk) as (_ & H1 & H2).
      destruct (decide (i < num_factored τs (lty_ty t0))) as [Hi|Hi].
      + destruct (H1 Hi) as (τj & _ & Hp).
        destruct (JStat_ExpPrem _ _ _ _ _ _ _ _ _ Hp) as (G & A & N & U & O & Hj & _ & _ & HU & _).
        split; [by eapply IsExpOrPat_JStat|]. intros x Hx.
        rewrite (BU_root _ _ _ _ _ _ Hj) in Hx. simpl in *. subst U. left; rewrite BU_node; by simpl.
      + destruct (H2 ltac:(lia)) as (a & _ & Hp).
        destruct (JStat_ExpPrem _ _ _ _ _ _ _ _ _ Hp) as (G & A & N & U & O & Hj & _ & _ & HU & _).
        split; [by eapply IsExpOrPat_JStat|]. intros x Hx.
        rewrite (BU_root _ _ _ _ _ _ Hj) in Hx. simpl in *. subst U. left; rewrite BU_node; by simpl.
    - apply adequacy_Let in Hv as (k0 & k1 & -> & Hv0 & Hv1 & H0 & H1).
      destruct (JStat_ExpPrem _ _ _ _ _ _ _ _ _ H0) as (G0' & A0 & N0 & U0 & O0 & Hj0 & _ & _ & HU0 & HO0).
      destruct (JStat_ExpPrem _ _ _ _ _ _ _ _ _ H1) as (G1 & A1 & N1 & U1 & O1 & Hj1 & _ & _ & HU1 & _).
      destruct i as [|[|i]]; simpl in Hk; try done; injection Hk as <-.
      + split; [by eapply IsExpOrPat_JStat|]. intros x Hx.
        rewrite (BU_root _ _ _ _ _ _ Hj0) in Hx. simpl in *. subst U0. left; rewrite BU_node; by simpl.
      + split; [by eapply IsExpOrPat_JStat|]. intros x Hx. rewrite (BU_root _ _ _ _ _ _ Hj1) in Hx. simpl in Hx. subst U1. rewrite (AlCtxEq_U _ _ HO0) in Hx.
        destruct (claim_rem k0 Hv0 (Hcck 0 k0 eq_refl) (IsExpOrPat_JStat _ _ _ _ _ _ Hj0)) as [_ I0].
        rewrite !(BU_root _ _ _ _ _ _ Hj0) in I0. simpl in I0. subst U0.
        destruct (I0 x Hx) as [?|(q & Hq)]; [by left|right; exists (0 :: q); by apply (IntroAt_cons _ _ 0 k0)].
    - apply adequacy_Pattern in Hv as (_ & k' & -> & _ & Hp). destruct i as [|i]; simpl in Hk; [|done].
      injection Hk as <-. destruct (JStat_ExpPrem _ _ _ _ _ _ _ _ _ Hp) as (G & A & N & U & O & Hj & _ & _ & HU & _).
      split; [by eapply IsExpOrPat_JStat|]. intros x Hx.
      rewrite (BU_root _ _ _ _ _ _ Hj) in Hx. simpl in *. subst U. left; rewrite BU_node; by simpl.
    - apply adequacy_Case in Hv as (_ & Hlen & (k0 & Hk0 & _ & Hp0) & Hks). destruct i as [|i].
      + rewrite Hk0 in Hk. injection Hk as <-.
        destruct (JStat_ExpPrem _ _ _ _ _ _ _ _ _ Hp0) as (G & A & N & U & O & Hj & _ & _ & HU & _).
        split; [by eapply IsExpOrPat_JStat|]. intros x Hx.
        rewrite (BU_root _ _ _ _ _ _ Hj) in Hx. simpl in *. subst U. left; rewrite BU_node; by simpl.
      + destruct (lookup_lt_is_Some_2 pats i) as [pt Hpt]; [apply lookup_lt_Some in Hk; lia|].
        destruct (Hks i pt k Hpt Hk) as (_ & Hp).
        destruct (JStat_PatPrem _ _ _ _ _ _ _ _ _ _ Hp) as (G & A & N & U & O & Hj & _ & _ & HU & _).
        split; [by eapply IsExpOrPat_JStat|]. intros x Hx.
        rewrite (BU_root _ _ _ _ _ _ Hj) in Hx. simpl in *. subst U. left; rewrite BU_node; by simpl.
    - apply adequacy_Start in Hv as (_ & k' & -> & _ & Hp). destruct i as [|i]; simpl in Hk; [|done].
      injection Hk as <-. destruct (JStat_ExpPrem _ _ _ _ _ _ _ _ _ Hp) as (G & A' & N' & U' & O & Hj & _ & _ & HU & _).
      split; [by eapply IsExpOrPat_JStat|]. intros x Hx.
      rewrite (BU_root _ _ _ _ _ _ Hj) in Hx. simpl in *. subst U'. left; rewrite BU_node; by simpl.
    - apply adequacy_Tags in Hv as (_ & k' & -> & _ & Hp). destruct i as [|i]; simpl in Hk; [|done].
      injection Hk as <-. destruct (JStat_ExpPrem _ _ _ _ _ _ _ _ _ Hp) as (G & A' & N' & U' & O & Hj & _ & _ & HU & _).
      split; [by eapply IsExpOrPat_JStat|]. intros x Hx.
      rewrite (BU_root _ _ _ _ _ _ Hj) in Hx. simpl in *. subst U'. left; rewrite BU_node; by simpl.
    - apply adequacy_Field in Hv as (_ & k' & -> & _ & Hp). destruct i as [|i]; simpl in Hk; [|done].
      injection Hk as <-. destruct (JStat_ExpPrem _ _ _ _ _ _ _ _ _ Hp) as (G & A' & N' & U' & O & Hj & _ & _ & HU & _).
      split; [by eapply IsExpOrPat_JStat|]. intros x Hx.
      rewrite (BU_root _ _ _ _ _ _ Hj) in Hx. simpl in *. subst U'. left; rewrite BU_node; by simpl.
    - apply adequacy_After in Hv as (_ & k' & -> & _ & Hp). destruct i as [|i]; simpl in Hk; [|done].
      injection Hk as <-. destruct (JStat_ExpPrem _ _ _ _ _ _ _ _ _ Hp) as (G & A' & N' & U' & O & Hj & _ & _ & HU & _).
      split; [by eapply IsExpOrPat_JStat|]. intros x Hx.
      rewrite (BU_root _ _ _ _ _ _ Hj) in Hx. simpl in *. subst U'. left; rewrite BU_node; by simpl.
    - apply adequacy_LetRegion in Hv as (_ & k' & -> & _ & Hp). destruct i as [|i]; simpl in Hk; [|done].
      injection Hk as <-. destruct (JStat_ExpPrem _ _ _ _ _ _ _ _ _ Hp) as (G & A' & N' & U' & O & Hj & _ & _ & HU & _).
      split; [by eapply IsExpOrPat_JStat|]. intros x Hx.
      rewrite (BU_root _ _ _ _ _ _ Hj) in Hx. simpl in *. subst U'. left; rewrite BU_node; by simpl.
  Qed.

  (** lem:claim-removal's last sentence: at every boundary of the derivation
      (every node's input and output), a member of [U] is in the root's
      input [U] or is introduced by a T-DataConstructor or T-App at an actual
      address. *)
  Theorem lem_claim_removal_at t :
    TValid DD FD t → ClauseComplete t → IsExpOrPat (tconcl t) →
    ∀ p sd x, x ∈ BU t (MkBnd p sd) → x ∈ BU t (MkBnd [] SIn) ∨ ∃ q, IntroAt t q x.
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc HE p sd x Hx.
    destruct p as [|i p].
    - destruct sd; [by left|]. by apply (claim_rem _ Hv Hcc HE).
    - unfold BU, nodeJ, label_at in Hx. simpl in Hx. destruct (ks !! i) as [k|] eqn:Hk; simpl in Hx; [|done].
      change (x ∈ BU k (MkBnd p sd)) in Hx.
      pose proof (TValid_child (DD := DD) (FD := FD) lab ks i k Hv Hk) as Hvk.
      assert (Hcck : ClauseComplete k).
      { apply ClauseComplete_node in Hcc as [_ Hcc']. rewrite Forall_forall in Hcc'. apply Hcc'. by eapply elem_of_list_lookup_2. }
      destruct (child_in_U lab ks i k Hv Hcc HE Hk) as [HEk Hin].
      rewrite Forall_forall in IH. pose proof (IH k ltac:(by eapply elem_of_list_lookup_2) Hvk Hcck HEk p sd x Hx) as [Hy|(q & Hq)].
      + by apply Hin.
      + right. exists (i :: q). by apply (IntroAt_cons _ _ i k).
  Qed.
End consequences.
