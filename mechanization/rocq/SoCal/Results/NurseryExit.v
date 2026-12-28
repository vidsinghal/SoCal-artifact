(** * Removal from the pending-location set (lem:nursery-exit)

    The Rocq counterpart of Lean's [DNode.RemovesAs], [FlowEdge.pending_exit],
    [FlowLe.pending_leaves] and [lem_nursery_exit]
    ([Results/NurseryExit.lean]), on the boundary sets of
    [Results.ClaimFlow] ([BN]).

    - [RemovesAs DD lab x]: the four removal forms, at a node's own label:
      T-DataConstructor at destination [x] (1) or with [x] one of its
      field-link locations [L_j^ρ] (2); T-App with [x] in its output
      family, [x] on the output's atom at the output's position or a
      descendant of it (3); the [N_r] subtraction of a T-DataConstructor or
      a T-LetLoc-Advance-Tags, [x] on that rule's destination or chain-root
      atom at a proper extension of that rule's own position (4).
    - [Gen_N_exit]: along an edge of [◁] a pending location leaves only at
      one of the four forms, at the edge's own node, from that node's
      input. The other rules thread [N] or only add to it (lem:nursery (1));
      T-Pattern and the T-Case clause edges carry it unchanged.
    - [Flow_pending_leaves]: along [⪯], a location in the first boundary's
      [N] and absent from the last's leaves across some edge between them.
    - [lem_nursery_exit]: in a valid, clause-complete derivation of an
      expression judgment, a location in the input [N] and not in the
      output [N] is removed at some actual address, by one of the four
      forms; and every edge removing it is one of the four forms.
      Clause-completeness gives the path from the root's input to its
      output ([sandwich]); T-Case's shared output is every clause's output.

    Constructive: the family and proper-extension tests are decided
    ([ext_dec], with [PathOf_dec]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Decide Syntax Names Envs Results.Envs Traversal Deriv Results.Deriv
  Chains Typing Results.Typing Coherent Results.Coherent Results.AllocDomain Results.OutputAtoms Flow
  Results.Flow Results.Nursery Results.ClaimFlow Results.CallDisjoint.

(** ** The four removal forms *)

(** [x] is on atom [L] at a proper extension of [ρ]. *)
Definition ProperBelow (L : Atom) (ρ : Pos) (x : Loc) : Prop := ∃ π, π ≠ [] ∧ x = MkLoc L (pos_extend ρ π).

(** The removal forms of lem:nursery-exit at a node's label. *)
Definition RemovesAs (DD : Decls) (lab : TLabel) (x : Loc) : Prop :=
  match lrule lab, lconcl lab with
  | RData _ Ls _, JExp j =>
      match ej_e j with
      | EData _ l _ =>
          x = l ∨ (∃ a, a ∈ Ls ∧ x = MkLoc a (loc_pos l)) ∨ ProperBelow (loc_atom l) (loc_pos l) x
      | _ => False
      end
  | RApp _ _ _, JExp j =>
      ∃ π, PathOf DD (lty_ty (ej_t j)) π ∧ x = MkLoc (loc_atom (lty_loc (ej_t j))) (pos_extend (loc_pos (lty_loc (ej_t j))) π)
  | RTags _ L0, JExp j =>
      match ej_e j with
      | ELetLoc l (LAdvTags _ _) _ => ProperBelow L0 (loc_pos l) x
      | _ => False
      end
  | _, _ => False
  end.

(** Whether [x] is on [a] at [ρ] extended by a path satisfying [P]. *)
Definition ext_dec (P : Path → Prop) {HP : ∀ π, Decision (P π)} (a : Atom) (ρ : Pos) (x : Loc) :
  Decision (∃ π, P π ∧ x = MkLoc a (pos_extend ρ π)).
Proof.
  destruct x as [xa [xr xp]], ρ as [r p].
  destruct (decide (xa = a ∧ xr = r ∧ take (length p) xp = p ∧ P (drop (length p) xp))) as [Hy|Hn].
  - left. exists (drop (length p) xp). split; [apply Hy|]. unfold pos_extend. simpl.
    destruct Hy as (-> & -> & Ht & _). rewrite <-(take_drop (length p) xp) at 1. by rewrite Ht.
  - right. intros (π & Hp & Heq). unfold pos_extend in Heq. simpl in Heq. injection Heq as -> -> ->.
    apply Hn. split_and!; [done|done|by rewrite take_app_length|by rewrite drop_app_length].
Defined.

(** ** Along one edge *)

Section exit.
  Context {DD : Decls} {FD : list FunDecl}.

  Local Tactic Notation "body_child" hyp(Hvs) uconstr(adeq) :=
    apply adeq in Hvs as (Hrule & k & -> & _ & Hp);
    first [apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & HNk & HUk & HOk)
          |apply PatPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & HNk & HUk & HOk)].

  (** Along an edge of [◁], a pending location leaves only at one of the
      four forms, at the edge's own node, from that node's input. *)
  Theorem Gen_N_exit t b1 b2 x :
    TValid DD FD t → Gen t b1 b2 → x ∈ BN t b1 → x ∉ BN t b2 →
    ∃ q lab, label_at t q = Some lab ∧ b1 = MkBnd q SIn ∧ RemovesAs DD lab x.
  Proof.
    intros Hv Hg Hx Hx'.
    destruct Hg as [p r Hr Hos Hb|p r Hr Hbr Hb Hb0|p r Hr Hbr Hb Hb0|p Hr Hb Hb0|p Hr Hb0 Hb1|p Hr Hb Hb1
      |p i Hr Hi Hb Hbi|p i Hr Hi Hb Hbi];
      destruct (rname_at_Some _ _ _ Hr) as (s & Hs & Hrn); pose proof (TValid_subtree _ _ _ Hv Hs) as Hvs;
      assert (Hls : label_at t p = Some (rlabel s)) by (unfold label_at; by rewrite Hs);
      destruct s as [lab ks].
    - (* a one-step node: T-DataConstructor or T-App *)
      shapes Hvs; simpl in Hrn; subst r; try (kill_rule Hos).
      + exfalso. destruct j as [Θ [Γ Σ C] [A N U] e τ [A' N' U']]. apply adequacy_Var in Hvs as [Hr' _].
        destruct e as [[z|l]| | | | | |]; try done. destruct Hr' as (_ & _ & _ & (_ & HN & _)).
        rewrite (BN_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx. rewrite (BN_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'.
        simpl in *. by subst.
      + exfalso. destruct j as [Θ [Γ Σ C] [A N U] e τ [A' N' U']]. apply adequacy_ConcLoc in Hvs as [Hr' _].
        destruct e as [[z|l]| | | | | |]; try done. destruct Hr' as (_ & _ & _ & (_ & HN & _)).
        rewrite (BN_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx. rewrite (BN_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'.
        simpl in *. by subst.
      + (* T-App: the output family (3) *)
        destruct G0 as [Γ Σ C], Ω0 as [A N U], Ω1 as [A' N' U'].
        apply adequacy_App in Hvs as (Hr' & _). simpl in Hr'.
        destruct Hr' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HN & _).
        rewrite (BN_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx. rewrite (BN_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'.
        simpl in Hx, Hx'. exists p; eexists; split_and!; [exact Hls|done|]. unfold RemovesAs. simpl.
        destruct (ext_dec (PathOf DD (lty_ty t0)) (loc_atom (lty_loc t0)) (loc_pos (lty_loc t0)) x) as [H|H]; [done|].
        exfalso. apply Hx', HN. by split.
      + (* T-DataConstructor: destination (1), field link (2), [N_r] (4) *)
        destruct G0 as [Γ Σ C], Ω0 as [A N U], Ω1 as [A' N' U'].
        apply adequacy_Data in Hvs as (Hr' & _). simpl in Hr'.
        destruct Hr' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HN & _).
        rewrite (BN_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx. rewrite (BN_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'.
        simpl in Hx, Hx'. exists p; eexists; split_and!; [exact Hls|done|]. unfold RemovesAs. simpl.
        destruct (decide (x = l)) as [->|H1]; [by left|]. right.
        destruct (decide (loc_pos x = loc_pos l ∧ loc_atom x ∈ Ls)) as [[Hp Ha]|H2].
        * left. exists (loc_atom x). split; [done|]. destruct x as [xa xp]. simpl in *. by subst.
        * right. destruct (ext_dec (λ π : Path, π ≠ []) (loc_atom l) (loc_pos l) x) as [H3|H3]; [exact H3|].
          exfalso. apply Hx', HN. split_and!; [done|done| |].
          -- intros a Ha ->. apply H2. by split.
          -- intros (K' & j' & π' & _ & _ & ->). apply H3. by exists (MkKey K' j' :: π').
    - (* into a body: T-LetLoc-Advance-Tags subtracts its [N_r] (4); the others keep or add *)
      shapes Hvs; simpl in Hrn; subst r; try (kill_rule Hbr).
      1: exfalso; body_child Hvs adequacy_Pattern.
      6: exfalso; body_child Hvs adequacy_LetRegion.
      1, 6: rewrite (BN_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx;
        rewrite (BN_child t p _ 0 k SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx'; simpl in *; by subst.
      + exfalso. body_child Hvs adequacy_Start.
        rewrite (BN_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx.
        rewrite (BN_child t p _ 0 k SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx'. simpl in Hx, Hx'.
        apply Hx', HNk. by left.
      + body_child Hvs adequacy_Tags.
        rewrite (BN_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx.
        rewrite (BN_child t p _ 0 k SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx'. simpl in Hx, Hx'.
        exists p; eexists; split_and!; [exact Hls|done|]. unfold RemovesAs. simpl.
        destruct (ext_dec (λ π : Path, π ≠ []) L0 (loc_pos l) x) as [H3|H3]; [exact H3|].
        exfalso. apply Hx', HNk. split; [by left|]. intros (κ & π' & _ & _ & ->). apply H3. by exists (κ :: π').
      + exfalso. body_child Hvs adequacy_Field.
        rewrite (BN_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx.
        rewrite (BN_child t p _ 0 k SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx'. simpl in Hx, Hx'.
        apply Hx'. rewrite <-HNk. by apply elem_of_union_l.
      + exfalso. body_child Hvs adequacy_After.
        rewrite (BN_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx.
        rewrite (BN_child t p _ 0 k SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx'. simpl in Hx, Hx'.
        apply Hx', HNk. by left.
    - (* out of a body: the output is the body's *)
      exfalso. shapes Hvs; simpl in Hrn; subst r; try (kill_rule Hbr).
      6: { destruct Ω1 as [A' N' U']. body_child Hvs adequacy_LetRegion. destruct HOk as (_ & HN' & _).
           rewrite (BN_child t p _ 0 k SOut _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx.
           rewrite (BN_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'. simpl in *. by rewrite HN' in Hx. }
      1: body_child Hvs adequacy_Pattern. 2: body_child Hvs adequacy_Start. 3: body_child Hvs adequacy_Tags.
      4: body_child Hvs adequacy_Field. 5: body_child Hvs adequacy_After.
      all: rewrite (BN_child t p _ 0 k SOut _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx;
        rewrite (BN_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'; simpl in *;
        apply Hx'; by rewrite (AlCtxEq_N _ _ HOk).
    - (* T-Let: into the first premise *)
      exfalso. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Let in Hvs as (k0 & k1 & -> & _ & _ & H0 & _).
      apply ExpPrem_inv in H0 as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & HNk & _ & _).
      rewrite (BN_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx.
      rewrite (BN_child t p _ 0 k0 SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx'. simpl in *. by subst.
    - (* T-Let: from the first premise to the second *)
      exfalso. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Let in Hvs as (k0 & k1 & -> & _ & _ & H0 & H1).
      apply ExpPrem_inv in H0 as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & _ & _ & HO0).
      apply ExpPrem_inv in H1 as (Gk1 & Ak1 & Nk1 & Uk1 & Ok1 & Hc1 & _ & _ & HN1 & _ & _).
      rewrite (BN_child t p _ 0 k0 SOut _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx.
      rewrite (BN_child t p _ 1 k1 SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc1)) in Hx'. simpl in *.
      apply Hx'. subst. by rewrite (AlCtxEq_N _ _ HO0).
    - (* T-Let: the second premise's output *)
      exfalso. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Let in Hvs as (k0 & k1 & -> & _ & _ & _ & H1).
      apply ExpPrem_inv in H1 as (Gk1 & Ak1 & Nk1 & Uk1 & Ok1 & Hc1 & _ & _ & _ & _ & HO1).
      rewrite (BN_child t p _ 1 k1 SOut _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc1)) in Hx.
      rewrite (BN_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'. simpl in *. apply Hx'. by rewrite (AlCtxEq_N _ _ HO1).
    - (* T-Case: into a clause *)
      exfalso. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Case in Hvs as (_ & Hlen & _ & Hks).
      destruct (child_of_HasBnd t p i Hbi) as (s' & k & Hs' & Hk). rewrite Hs in Hs'. injection Hs' as <-. simpl in Hk.
      destruct i as [|i]; [lia|].
      destruct (lookup_lt_is_Some_2 pats i) as [pt Hpt]; [apply lookup_lt_Some in Hk; lia|].
      destruct (Hks i pt k Hpt Hk) as (_ & Hp).
      apply PatPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & HNk & _ & _).
      rewrite (BN_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx.
      rewrite (BN_child t p _ (S i) k SIn _ _ _ _ _ Hs Hk ltac:(by rewrite Hc)) in Hx'. simpl in *. by subst.
    - (* T-Case: a clause's output is the shared output *)
      exfalso. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Case in Hvs as (_ & Hlen & _ & Hks).
      destruct (child_of_HasBnd t p i Hbi) as (s' & k & Hs' & Hk). rewrite Hs in Hs'. injection Hs' as <-. simpl in Hk.
      destruct i as [|i]; [lia|].
      destruct (lookup_lt_is_Some_2 pats i) as [pt Hpt]; [apply lookup_lt_Some in Hk; lia|].
      destruct (Hks i pt k Hpt Hk) as (_ & Hp).
      apply PatPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & _ & _ & HOk).
      rewrite (BN_child t p _ (S i) k SOut _ _ _ _ _ Hs Hk ltac:(by rewrite Hc)) in Hx.
      rewrite (BN_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'. simpl in *. apply Hx'. by rewrite (AlCtxEq_N _ _ HOk).
  Qed.
End exit.

(** ** Along [⪯] *)

(** Between two boundaries of [⪯], a location present at the first and
    absent at the second leaves across some edge between them. *)
Lemma Flow_pending_leaves t u w x :
  Flow t u w → x ∈ BN t u → x ∉ BN t w →
  ∃ b1 b2, Flow t u b1 ∧ Gen t b1 b2 ∧ Flow t b2 w ∧ x ∈ BN t b1 ∧ x ∉ BN t b2.
Proof.
  intros (Hu & Hw & Hr) Hx Hx'.
  destruct (rtc_first_entry (Gen t) (λ b, x ∉ BN t b) u w Hr ltac:(by intros Hn; apply Hn) Hx') as (b1 & b2 & H1 & Hg & Hb1 & Hb2 & H2).
  destruct (Gen_BndIn t _ _ Hg) as [Hi1 Hi2].
  exists b1, b2. split_and!; [by split_and!|done|by split_and!| |done].
  by destruct (decide (x ∈ BN t b1)).
Qed.

(** ** lem:nursery-exit *)

Section nursery_exit.
  Context {DD : Decls} {FD : list FunDecl}.

  (** lem:nursery-exit (Removal from the pending-location set). Let [t] be
      a clause-complete derivation of the expression judgment and [x] stand
      in its input [N] and not in its output. Then some rule of [t] (an
      actual address [q], across an edge leaving [q]'s input) removes [x],
      and every edge of [t] that removes [x] leaves the input of a node of
      one of the four forms ([RemovesAs]). *)
  Theorem lem_nursery_exit t Θ G Ω e τ Ω' x :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') → x ∈ ac_N Ω → x ∉ ac_N Ω' →
    (∃ q lab b, label_at t q = Some lab ∧ Gen t (MkBnd q SIn) b ∧ x ∈ BN t (MkBnd q SIn) ∧ x ∉ BN t b ∧
       RemovesAs DD lab x) ∧
    (∀ b1 b2, Gen t b1 b2 → x ∈ BN t b1 → x ∉ BN t b2 →
       ∃ q lab, label_at t q = Some lab ∧ b1 = MkBnd q SIn ∧ RemovesAs DD lab x).
  Proof.
    intros Hv Hcc Hc Hx Hx'.
    split; [|intros b1 b2 Hg H1 H2; exact (Gen_N_exit t b1 b2 x Hv Hg H1 H2)].
    assert (HE : ExpClause (tconcl t)) by (by rewrite Hc).
    destruct (sandwich (DD := DD) (FD := FD) t Hv Hcc HE (MkBnd [] SOut) (HasBnd_root t HE)) as [Hfl _].
    assert (Hx0 : x ∈ BN t (MkBnd [] SIn)) by (by rewrite (BN_at t [] t SIn Θ G Ω τ Ω' (subtree_at_root t) ltac:(by rewrite Hc))).
    assert (Hx0' : x ∉ BN t (MkBnd [] SOut)) by (by rewrite (BN_at t [] t SOut Θ G Ω τ Ω' (subtree_at_root t) ltac:(by rewrite Hc))).
    destruct (Flow_pending_leaves t _ _ x Hfl Hx0 Hx0') as (b1 & b2 & _ & Hg & _ & H1 & H2).
    destruct (Gen_N_exit t b1 b2 x Hv Hg H1 H2) as (q & lab & Hl & -> & Hrem).
    exists q, lab, b2. done.
  Qed.
End nursery_exit.
