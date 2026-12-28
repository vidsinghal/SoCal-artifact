(** * Consumable values and pending locations along the flow graph

    The consumable-value set [U] and the pending-location set [N] at each
    boundary of a typing tree (def:uenv-flow's boundaries, [Bnd]), read off
    the node at the boundary's address: its input sets at [In], its output
    sets at [Out]. Boundaries are told apart by address, never by the
    judgment or subtree there.

    - One edge of [◁] ([Gen]): a member of [U] is lost only across a
      T-DataConstructor (input to output: consumption, [Consumes]) or across
      a T-LetRegion's conclusion (masking: a root of the node's own region,
      a region outside the node's [Θ]) — [Gen_U_step]; a location enters [N]
      only across a [letloc] rule's entry into its continuation, on the atom
      it binds, at that rule's position or a descendant of it, an atom
      fresh for the rule's six inputs — [Gen_N_step].
    - Branches ([Branch], a finite list): the root's output belongs to every
      branch; a branch member after another has an immediate predecessor on
      the branch ([branch_pred]); a branch holding a boundary of a subtree
      holds the subtree's input ([branch_in_mem]).
    - lem:nonreintro, lem:claim-removal-branch, cor:claim-removal-nominated,
      cor:claim-removal-first and cor:claim-removal-reader-first.

    Constructive: boundaries are finite ([all_bnds]) and [Flow] is
    decidable ([Flow_dec]); least and greatest elements are found by the
    rank ([rank]), which [Gen] strictly increases. No decidability of an
    occurrence in an allocation family is used: [U] and [N] are finite
    sets. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Decide Syntax Names Envs Results.Envs Traversal Deriv Results.Deriv
  Chains Typing Results.Typing Coherent Results.Coherent Results.AllocDomain Results.OutputAtoms Flow
  Results.Flow Results.Nursery.

(** ** The sets at a boundary *)

Definition nodeJ (t : rtree TLabel) (p : NodeAddr) : option (Theta * TyCtx * AlCtx * LTy * AlCtx) :=
  label_at t p ≫= λ lab, JStat (lconcl lab).

Definition side_ctx (sd : Side) (Ω Ω' : AlCtx) : AlCtx := match sd with SIn => Ω | SOut => Ω' end.

(** [U(b)], [N(b)]; empty off the tree. *)
Definition BU (t : rtree TLabel) (b : Bnd) : LocSet :=
  match nodeJ t (b_addr b) with Some (_, _, Ω, _, Ω') => ac_U (side_ctx (b_side b) Ω Ω') | None => ∅ end.
Definition BN (t : rtree TLabel) (b : Bnd) : LocSet :=
  match nodeJ t (b_addr b) with Some (_, _, Ω, _, Ω') => ac_N (side_ctx (b_side b) Ω Ω') | None => ∅ end.

(** A name occurs in one of the six static components at [b]: [Γ, Σ, C]
    and the side's [A, N, U]. *)
Definition BOcc (t : rtree TLabel) (b : Bnd) (a : Name) : Prop :=
  match nodeJ t (b_addr b) with
  | Some (_, G, Ω, _, Ω') => StaticOcc G (side_ctx (b_side b) Ω Ω') a
  | None => False
  end.

Lemma nodeJ_at t p s : subtree_at t p = Some s → nodeJ t p = JStat (tconcl s).
Proof. intros Hs. unfold nodeJ, label_at. by rewrite Hs. Qed.

Lemma nodeJ_child t p s i k :
  subtree_at t p = Some s → rkids s !! i = Some k → nodeJ t (p ++ [i]) = JStat (tconcl k).
Proof. intros Hs Hk. apply nodeJ_at. rewrite subtree_at_snoc, Hs. done. Qed.

Lemma BU_at t p s sd Θ G Ω τ Ω' :
  subtree_at t p = Some s → JStat (tconcl s) = Some (Θ, G, Ω, τ, Ω') → BU t (MkBnd p sd) = ac_U (side_ctx sd Ω Ω').
Proof. intros Hs Hj. unfold BU. simpl. by rewrite (nodeJ_at t p s Hs), Hj. Qed.

Lemma BN_at t p s sd Θ G Ω τ Ω' :
  subtree_at t p = Some s → JStat (tconcl s) = Some (Θ, G, Ω, τ, Ω') → BN t (MkBnd p sd) = ac_N (side_ctx sd Ω Ω').
Proof. intros Hs Hj. unfold BN. simpl. by rewrite (nodeJ_at t p s Hs), Hj. Qed.

Lemma BOcc_at t p s sd Θ G Ω τ Ω' a :
  subtree_at t p = Some s → JStat (tconcl s) = Some (Θ, G, Ω, τ, Ω') →
  BOcc t (MkBnd p sd) a ↔ StaticOcc G (side_ctx sd Ω Ω') a.
Proof. intros Hs Hj. unfold BOcc. simpl. by rewrite (nodeJ_at t p s Hs), Hj. Qed.

Lemma JStat_exp j : JStat (JExp j) = Some (ej_theta j, ej_ty j, ej_in j, ej_t j, ej_out j).
Proof. done. Qed.

(** A member of [U] puts its atom among the static components. *)
Lemma BU_occ t b x : x ∈ BU t b → BOcc t b (NAtom (loc_atom x)).
Proof.
  unfold BU, BOcc. destruct (nodeJ t (b_addr b)) as [[[[[Θ G] Ω] τ] Ω']|]; [|set_solver].
  intros Hx. do 5 right. apply elem_of_locset_names. exists x. split; [done|]. by left.
Qed.

(** ** Consumption and masking *)

(** A T-DataConstructor at [p] consuming [x]: in its input [U], not in its
    output. *)
Definition Consumes (t : rtree TLabel) (p : NodeAddr) (x : Loc) : Prop :=
  (∃ s τs Ls Ls', subtree_at t p = Some s ∧ lrule (rlabel s) = RData τs Ls Ls') ∧
  x ∈ BU t (MkBnd p SIn) ∧ x ∉ BU t (MkBnd p SOut).

(** A T-LetRegion at [p], binding region [R], masking [x]: [x] is in its
    body's output [U] and not in its own, at [R.ε] — the root of the node's
    own region, which is outside the node's [Θ]. *)
Definition Masks (t : rtree TLabel) (p : NodeAddr) (x : Loc) : Prop :=
  rname_at t p = Some NLetRegionR ∧
  x ∈ BU t (MkBnd (p ++ [0]) SOut) ∧ x ∉ BU t (MkBnd p SOut) ∧
  ∃ lab Θ G Ω e τa τ Ω' R, label_at t p = Some lab ∧ lconcl lab = JExp (MkEJ Θ G Ω (ELetRegion R τa e) τ Ω') ∧
    Θ !! R = None ∧ loc_pos x = MkPos R [].

Section steps.
  Context {DD : Decls} {FD : list FunDecl}.

  Lemma IsExpOrPat_of_HasBnd t p s : HasBnd t p → subtree_at t p = Some s → IsExpOrPat (tconcl s).
  Proof.
    intros [(lab & Hl & He) _] Hs. unfold label_at in Hl. rewrite Hs in Hl. injection Hl as <-.
    unfold tconcl. destruct (lconcl (rlabel s)); done.
  Qed.

  Lemma AlCtxEq_U O1 O2 : AlCtxEq O1 O2 → ac_U O1 = ac_U O2.
  Proof. by intros (_ & _ & ?). Qed.
  Lemma AlCtxEq_N O1 O2 : AlCtxEq O1 O2 → ac_N O1 = ac_N O2.
  Proof. by intros (_ & ? & _). Qed.

  (** A leaf with one step: [U] only shrinks at T-DataConstructor. *)
  Lemma leaf_U lab ks Θ G Ω τ Ω' x :
    TValid DD FD (RNode lab ks) → JStat (lconcl lab) = Some (Θ, G, Ω, τ, Ω') →
    one_step (rule_name (lrule lab)) → x ∈ ac_U Ω → x ∉ ac_U Ω' →
    ∃ τs Ls Ls', lrule lab = RData τs Ls Ls'.
  Proof.
    intros Hv Hj Hos Hx Hx'. destruct (TValid_shape _ _ Hv) as
      [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - exfalso. destruct j as [Θ0 [Γ Σ C] [A N U] e t [A' N' U']]. apply adequacy_Var in Hv as [Hr _].
      simpl in Hj. injection Hj as <- <- <- <- <-. destruct e as [[z|l]| | | | | |]; try done.
      destruct Hr as (_ & _ & _ & (_ & _ & HU)). simpl in *. subst. done.
    - exfalso. destruct j as [Θ0 [Γ Σ C] [A N U] e t [A' N' U']]. apply adequacy_ConcLoc in Hv as [Hr _].
      simpl in Hj. injection Hj as <- <- <- <- <-. destruct e as [[z|l]| | | | | |]; try done.
      destruct Hr as (_ & _ & _ & (_ & _ & HU)). simpl in *. subst. done.
    - exfalso. destruct Hs as (ts & xs & ef & Θ0 & [Γ Σ C] & [A N U] & fn & locs & args & t & [A' N' U'] & ->).
      apply adequacy_App in Hv as (Hr & _). simpl in Hj. injection Hj as <- <- <- <- <-. simpl in Hr, Hx, Hx'.
      destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ->). set_solver.
    - destruct Hs as (τs & Ls & Ls' & Θ0 & G0 & Ω0 & K & l & args & t & Ω0' & ->). by eexists _, _, _.
    - destruct Hs as (mid & Θ0 & Γ & Σ & C & Ω0 & x0 & t1 & e1 & e2 & t & Ω0' & ->). simpl in Hos.
      repeat destruct Hos as [Hos|Hos]; discriminate.
    - destruct Hs as (Θ0 & s0 & Γ & Σ & C & Ω0 & K & bs & e & t & Ω0' & ->). simpl in Hos.
      repeat destruct Hos as [Hos|Hos]; discriminate.
    - destruct Hs as (s0 & Θ0 & G0 & Ω0 & v & pats & t & Ω0' & ->). simpl in Hos.
      repeat destruct Hos as [Hos|Hos]; discriminate.
    - destruct Hs as (Θ0 & Γ & Σ & C & A & N & U & l & R & τ0 & e & t & Ω0' & ->). simpl in Hos.
      repeat destruct Hos as [Hos|Hos]; discriminate.
    - destruct Hs as (τs & L0 & Θ0 & Γ & Σ & C & A & N & U & l & l' & K & e & t & Ω0' & ->). simpl in Hos.
      repeat destruct Hos as [Hos|Hos]; discriminate.
    - destruct Hs as (Θ0 & Γ & Σ & C & A & N & U & l & l' & K & jj & t0 & e & t & Ω0' & ->). simpl in Hos.
      repeat destruct Hos as [Hos|Hos]; discriminate.
    - destruct Hs as (Θ0 & Γ & Σ & C & A & N & U & l & t' & e & t & Ω0' & ->). simpl in Hos.
      repeat destruct Hos as [Hos|Hos]; discriminate.
    - destruct Hs as (A2 & U2 & Θ0 & G0 & A & N & U & R & τa & e & t & Ω0' & ->). simpl in Hos.
      repeat destruct Hos as [Hos|Hos]; discriminate.
    - destruct Hs as (Nb & Θ0 & fd & ->). done.
    - destruct Hs as (R & L & Θ0 & P & t & Ω0' & ->). done.
  Qed.
End steps.

Lemma JStat_of_ExpOrPat J : IsExpOrPat J → ∃ Θ G Ω τ Ω', JStat J = Some (Θ, G, Ω, τ, Ω').
Proof. destruct J as [j|j| |]; simpl; try done; intros _; by do 5 eexists. Qed.

Lemma BU_child t p s i k sd Θ G Ω τ Ω' :
  subtree_at t p = Some s → rkids s !! i = Some k → JStat (tconcl k) = Some (Θ, G, Ω, τ, Ω') →
  BU t (MkBnd (p ++ [i]) sd) = ac_U (side_ctx sd Ω Ω').
Proof. intros Hs Hk Hj. unfold BU. simpl. by rewrite (nodeJ_child t p s i k Hs Hk), Hj. Qed.

Lemma BN_child t p s i k sd Θ G Ω τ Ω' :
  subtree_at t p = Some s → rkids s !! i = Some k → JStat (tconcl k) = Some (Θ, G, Ω, τ, Ω') →
  BN t (MkBnd (p ++ [i]) sd) = ac_N (side_ctx sd Ω Ω').
Proof. intros Hs Hk Hj. unfold BN. simpl. by rewrite (nodeJ_child t p s i k Hs Hk), Hj. Qed.

Lemma HasBnd_JStat t p : HasBnd t p → ∃ s Θ G Ω τ Ω', subtree_at t p = Some s ∧ JStat (tconcl s) = Some (Θ, G, Ω, τ, Ω').
Proof.
  intros [(lab & Hl & He) _]. unfold label_at in Hl. destruct (subtree_at t p) as [s|] eqn:Hs; [|done].
  injection Hl as <-. destruct (JStat_of_ExpOrPat (tconcl s)) as (Θ & G & Ω & τ & Ω' & Hj).
  { unfold tconcl. destruct (lconcl (rlabel s)); done. }
  by exists s, Θ, G, Ω, τ, Ω'.
Qed.

Ltac kill_rule H := simpl in H; repeat destruct H as [H|H]; discriminate.

(** The fourteen rule shapes of a valid node, with fixed names. *)
Ltac shapes Hvs :=
  destruct (TValid_shape _ _ Hvs) as
    [(j & ->)|[(j & ->)
    |[(ts & xs & ef & Θ0 & G0 & Ω0 & fn & locs & args & t0 & Ω1 & ->)
    |[(τs & Ls & Ls' & Θ0 & G0 & Ω0 & K & l & args & t0 & Ω1 & ->)
    |[(mid & Θ0 & Γ & Σ & C & Ω0 & x0 & t1 & e1 & e2 & t0 & Ω1 & ->)
    |[(Θ0 & s0 & Γ & Σ & C & Ω0 & K & bs & e & t0 & Ω1 & ->)
    |[(s0 & Θ0 & G0 & Ω0 & v & pats & t0 & Ω1 & ->)
    |[(Θ0 & Γ & Σ & C & A & N & U & l & R & τ0 & e & t0 & Ω1 & ->)
    |[(τs & L0 & Θ0 & Γ & Σ & C & A & N & U & l & l' & K & e & t0 & Ω1 & ->)
    |[(Θ0 & Γ & Σ & C & A & N & U & l & l' & K & jj & t' & e & t0 & Ω1 & ->)
    |[(Θ0 & Γ & Σ & C & A & N & U & l & t' & e & t0 & Ω1 & ->)
    |[(A2 & U2 & Θ0 & G0 & A & N & U & R & τa & e & t0 & Ω1 & ->)
    |[(Nb & Θ0 & fd & ->)|(R & L & Θ0 & P & t0 & Ω1 & ->)]]]]]]]]]]]]].

(** A body rule's only child: its input [U] is the node's, its output [U]
    the node's output [U], at T-LetLoc-*, T-Pattern; T-LetRegion's input
    likewise. *)
Local Tactic Notation "body_child" hyp(Hvs) uconstr(adeq) :=
  apply adeq in Hvs as (Hrule & k & -> & _ & Hp);
  first [apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & HNk & HUk & HOk)
        |apply PatPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & HNk & HUk & HOk)].

Section ustep.
  Context {DD : Decls} {FD : list FunDecl}.

  (** One edge of [◁]: a member of [U] is lost only by consumption or
      masking. *)
  Theorem Gen_U_step t b1 b2 x :
    TValid DD FD t → Gen t b1 b2 → x ∈ BU t b1 → x ∉ BU t b2 →
    (∃ p, b1 = MkBnd p SIn ∧ b2 = MkBnd p SOut ∧ Consumes t p x) ∨
    (∃ p, b1 = MkBnd (p ++ [0]) SOut ∧ b2 = MkBnd p SOut ∧ Masks t p x).
  Proof.
    intros Hv Hg Hx Hx'.
    destruct Hg as [p r Hr Hos Hb|p r Hr Hbr Hb Hb0|p r Hr Hbr Hb Hb0|p Hr Hb Hb0|p Hr Hb0 Hb1|p Hr Hb Hb1
      |p i Hr Hi Hb Hbi|p i Hr Hi Hb Hbi];
      destruct (rname_at_Some _ _ _ Hr) as (s & Hs & Hrn); pose proof (TValid_subtree _ _ _ Hv Hs) as Hvs.
    - (* a one-step node *)
      left. exists p. split_and!; [done|done|]. split; [|done].
      destruct (HasBnd_JStat t p Hb) as (s' & Θ & G & Ω & τ & Ω' & Hs' & Hj). rewrite Hs in Hs'. injection Hs' as <-.
      rewrite (BU_at t p s SIn Θ G Ω τ Ω' Hs Hj) in Hx. rewrite (BU_at t p s SOut Θ G Ω τ Ω' Hs Hj) in Hx'.
      destruct s as [lab ks].
      destruct (leaf_U lab ks Θ G Ω τ Ω' x Hvs Hj ltac:(simpl in Hrn; by rewrite Hrn) Hx Hx') as (τs & Ls & Ls' & HR).
      by exists (RNode lab ks), τs, Ls, Ls'.
    - (* into a body *)
      exfalso. destruct s as [lab ks]. shapes Hvs; simpl in Hrn; subst r; try (kill_rule Hbr);
        [body_child Hvs adequacy_Pattern|body_child Hvs adequacy_Start|body_child Hvs adequacy_Tags
        |body_child Hvs adequacy_Field|body_child Hvs adequacy_After|body_child Hvs adequacy_LetRegion];
        rewrite (BU_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx;
        rewrite (BU_child t p _ 0 k SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx'; simpl in *; by subst.
    - (* out of a body *)
      destruct s as [lab ks]. shapes Hvs; simpl in Hrn; subst r; try (kill_rule Hbr).
      6: { (* T-LetRegion: masking *)
        right. exists p. split_and!; [done|done|]. destruct Ω1 as [A' N' U'].
        body_child Hvs adequacy_LetRegion. destruct HOk as (_ & _ & HU2).
        rewrite (BU_child t p _ 0 k SOut _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx.
        rewrite (BU_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'. simpl in Hx, Hx'.
        simpl in Hrule. destruct Hrule as (H1 & _ & _ & _ & H5 & _ & H7).
        assert (HxR : pos_region (loc_pos x) = R).
        { destruct (decide (pos_region (loc_pos x) = R)) as [?|Hne]; [done|]. exfalso. apply Hx'.
          rewrite H7. apply elem_of_filter. split; [done|]. by rewrite <-HU2. }
        split; [done|]. split.
        - rewrite (BU_child t p _ 0 k SOut _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)). done.
        - split; [rewrite (BU_at t p _ SOut _ _ _ _ _ Hs eq_refl); done|].
          eexists _, Θ0, G0, (MkAlCtx A N U), e, τa, t0, (MkAlCtx A' N' U'), R. split_and!.
          + unfold label_at. by rewrite Hs.
          + reflexivity.
          + done.
          + destruct x as [a [r π]]. simpl in *. subst r. f_equal. f_equal. exact (H5 (MkLoc a (MkPos R π)) ltac:(by rewrite <-HU2) eq_refl). }
      all: exfalso.
      1: body_child Hvs adequacy_Pattern. 2: body_child Hvs adequacy_Start. 3: body_child Hvs adequacy_Tags.
      4: body_child Hvs adequacy_Field. 5: body_child Hvs adequacy_After.
      all: rewrite (BU_child t p _ 0 k SOut _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx;
        rewrite (BU_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'; simpl in *;
        apply Hx'; by rewrite (AlCtxEq_U _ _ HOk).
    - (* T-Let: into the first premise *)
      exfalso. destruct s as [lab ks]. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Let in Hvs as (k0 & k1 & -> & _ & _ & H0 & _).
      apply ExpPrem_inv in H0 as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & _ & HUk & _).
      rewrite (BU_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx.
      rewrite (BU_child t p _ 0 k0 SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx'. simpl in *. by subst.
    - (* T-Let: from the first premise to the second *)
      exfalso. destruct s as [lab ks]. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Let in Hvs as (k0 & k1 & -> & _ & _ & H0 & H1).
      apply ExpPrem_inv in H0 as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & _ & _ & HO0).
      apply ExpPrem_inv in H1 as (Gk1 & Ak1 & Nk1 & Uk1 & Ok1 & Hc1 & _ & _ & _ & HU1 & _).
      rewrite (BU_child t p _ 0 k0 SOut _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx.
      rewrite (BU_child t p _ 1 k1 SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc1)) in Hx'. simpl in *.
      apply Hx'. rewrite <-HU1, (AlCtxEq_U _ _ HO0). done.
    - (* T-Let: the second premise's output *)
      exfalso. destruct s as [lab ks]. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Let in Hvs as (k0 & k1 & -> & _ & _ & _ & H1).
      apply ExpPrem_inv in H1 as (Gk1 & Ak1 & Nk1 & Uk1 & Ok1 & Hc1 & _ & _ & _ & _ & HO1).
      rewrite (BU_child t p _ 1 k1 SOut _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc1)) in Hx.
      rewrite (BU_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'. simpl in *. apply Hx'. by rewrite (AlCtxEq_U _ _ HO1).
    - (* T-Case: into a clause *)
      exfalso. destruct s as [lab ks]. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Case in Hvs as (_ & Hlen & _ & Hks).
      destruct (child_of_HasBnd t p i Hbi) as (s' & k & Hs' & Hk). rewrite Hs in Hs'. injection Hs' as <-. simpl in Hk.
      destruct i as [|i]; [lia|].
      destruct (lookup_lt_is_Some_2 pats i) as [pt Hpt]; [apply lookup_lt_Some in Hk; lia|].
      destruct (Hks i pt k Hpt Hk) as (_ & Hp).
      apply PatPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & _ & HUk & _).
      rewrite (BU_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx.
      rewrite (BU_child t p _ (S i) k SIn _ _ _ _ _ Hs Hk ltac:(by rewrite Hc)) in Hx'. simpl in *. by subst.
    - (* T-Case: a clause's output *)
      exfalso. destruct s as [lab ks]. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Case in Hvs as (_ & Hlen & _ & Hks).
      destruct (child_of_HasBnd t p i Hbi) as (s' & k & Hs' & Hk). rewrite Hs in Hs'. injection Hs' as <-. simpl in Hk.
      destruct i as [|i]; [lia|].
      destruct (lookup_lt_is_Some_2 pats i) as [pt Hpt]; [apply lookup_lt_Some in Hk; lia|].
      destruct (Hks i pt k Hpt Hk) as (_ & Hp).
      apply PatPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & _ & _ & HOk).
      rewrite (BU_child t p _ (S i) k SOut _ _ _ _ _ Hs Hk ltac:(by rewrite Hc)) in Hx.
      rewrite (BU_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'. simpl in *. apply Hx'. by rewrite (AlCtxEq_U _ _ HOk).
  Qed.
End ustep.

(** A [letloc] node: its bound location, the expression, and the rule's
    entry. *)
Definition LetlocAt (t : rtree TLabel) (p : NodeAddr) (l : Loc) (le : LocExpr) : Prop :=
  ∃ lab e Θ G Ω τ Ω', label_at t p = Some lab ∧ is_letloc_rule (lrule lab) = true ∧
    lconcl lab = JExp (MkEJ Θ G Ω (ELetLoc l le e) τ Ω').

Lemma LetlocAt_of t p lab ks l le e Θ G Ω τ Ω' :
  subtree_at t p = Some (RNode lab ks) → is_letloc_rule (lrule lab) = true →
  lconcl lab = JExp (MkEJ Θ G Ω (ELetLoc l le e) τ Ω') → LetlocAt t p l le.
Proof. intros Hs Hr Hl. exists lab, e, Θ, G, Ω, τ, Ω'. split_and!; [unfold label_at; by rewrite Hs|done|done]. Qed.

Section nstep.
  Context {DD : Decls} {FD : list FunDecl}.

  (** One edge of [◁]: a location enters [N] only at a [letloc] rule's
      entry into its continuation (lem:nursery (1)): on the bound atom, at
      the bound position or a descendant, the atom fresh for the rule's six
      inputs (lem:pinned). *)
  Theorem Gen_N_step t b1 b2 x :
    TValid DD FD t → Gen t b1 b2 → x ∉ BN t b1 → x ∈ BN t b2 →
    ∃ p l le Θ G Ω τ Ω', b1 = MkBnd p SIn ∧ b2 = MkBnd (p ++ [0]) SIn ∧ LetlocAt t p l le ∧
      nodeJ t p = Some (Θ, G, Ω, τ, Ω') ∧ loc_atom x = loc_atom l ∧
      FreshCtx (NAtom (loc_atom l)) G Ω ∧ ValidDesc DD Θ (loc_pos l) (loc_pos x).
  Proof.
    intros Hv Hg Hx Hx'.
    destruct Hg as [p r Hr Hos Hb|p r Hr Hbr Hb Hb0|p r Hr Hbr Hb Hb0|p Hr Hb Hb0|p Hr Hb0 Hb1|p Hr Hb Hb1
      |p i Hr Hi Hb Hbi|p i Hr Hi Hb Hbi];
      destruct (rname_at_Some _ _ _ Hr) as (s & Hs & Hrn); pose proof (TValid_subtree _ _ _ Hv Hs) as Hvs;
      destruct s as [lab ks].
    - (* a one-step node: [N] only shrinks *)
      exfalso. shapes Hvs; simpl in Hrn; subst r; try (kill_rule Hos).
      + destruct j as [Θ [Γ Σ C] [A N U] e τ [A' N' U']]. apply adequacy_Var in Hvs as [Hr' _].
        destruct e as [[z|l]| | | | | |]; try done. destruct Hr' as (_ & _ & _ & (_ & HN & _)).
        rewrite (BN_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx. rewrite (BN_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'.
        simpl in *. by subst.
      + destruct j as [Θ [Γ Σ C] [A N U] e τ [A' N' U']]. apply adequacy_ConcLoc in Hvs as [Hr' _].
        destruct e as [[z|l]| | | | | |]; try done. destruct Hr' as (_ & _ & _ & (_ & HN & _)).
        rewrite (BN_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx. rewrite (BN_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'.
        simpl in *. by subst.
      + destruct G0 as [Γ Σ C], Ω0 as [A N U], Ω1 as [A' N' U'].
        apply adequacy_App in Hvs as (Hr' & _). simpl in Hr'.
        destruct Hr' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HN & _).
        rewrite (BN_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx. rewrite (BN_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'.
        simpl in *. by apply Hx, (proj1 (HN x)).
      + destruct G0 as [Γ Σ C], Ω0 as [A N U], Ω1 as [A' N' U'].
        apply adequacy_Data in Hvs as (Hr' & _). simpl in Hr'.
        destruct Hr' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HN & _).
        rewrite (BN_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx. rewrite (BN_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'.
        simpl in *. by apply Hx, (proj1 (HN x)).
    - (* into a body: the four [letloc] rules add, the others pass [N] *)
      shapes Hvs; simpl in Hrn; subst r; try (kill_rule Hbr).
      1: exfalso; body_child Hvs adequacy_Pattern.
      6: exfalso; body_child Hvs adequacy_LetRegion.
      1, 6: rewrite (BN_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx;
        rewrite (BN_child t p _ 0 k SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx'; simpl in *; by subst.
      all: exists p.
      + (* T-LetLoc-Start *)
        body_child Hvs adequacy_Start. simpl in Hrule. destruct Hrule as (H1 & _ & H3 & H4 & _).
        exists l, (LStart R τ0), Θ0, (MkTyCtx Γ Σ C), (MkAlCtx A N U), t0, Ω1.
        rewrite (BN_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx.
        rewrite (BN_child t p _ 0 k SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx'. simpl in Hx, Hx'.
        apply HNk in Hx' as [Hx'|(π & Hπ & ->)]; [done|].
        split_and!; [done|done|by eapply LetlocAt_of|by rewrite (nodeJ_at t p _ Hs)|done|done|].
        rewrite H1. by apply ValidDesc_start.
      + (* T-LetLoc-Advance-Tags *)
        body_child Hvs adequacy_Tags. simpl in Hrule. destruct Hrule as (_ & _ & _ & _ & _ & _ & H7 & _).
        exists l, (LAdvTags l' K), Θ0, (MkTyCtx Γ Σ C), (MkAlCtx A N U), t0, Ω1.
        rewrite (BN_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx.
        rewrite (BN_child t p _ 0 k SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx'. simpl in Hx, Hx'.
        apply HNk in Hx' as [[Hx'|(q & Hq & ->)] _]; [done|].
        split_and!; [done|done|by eapply LetlocAt_of|by rewrite (nodeJ_at t p _ Hs)|done|done|].
        by apply ValidDesc_desc.
      + (* T-LetLoc-Advance-Field *)
        body_child Hvs adequacy_Field. simpl in Hrule. destruct Hrule as (_ & _ & _ & _ & _ & _ & _ & _ & H9 & _).
        exists l, (LAdvField l' K jj t'), Θ0, (MkTyCtx Γ Σ C), (MkAlCtx A N U), t0, Ω1.
        rewrite (BN_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx.
        rewrite (BN_child t p _ 0 k SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx'. simpl in Hx, Hx'.
        rewrite <-HNk in Hx'. apply elem_of_union in Hx' as [Hx'|Hx']; [done|]. apply elem_of_singleton in Hx' as ->.
        split_and!; [done|done|by eapply LetlocAt_of|by rewrite (nodeJ_at t p _ Hs)|done|done|].
        split; [done|by left].
      + (* T-LetLoc-After *)
        body_child Hvs adequacy_After. simpl in Hrule. destruct Hrule as (_ & _ & _ & _ & _ & _ & _ & _ & H9 & _).
        exists l, (LAfter t'), Θ0, (MkTyCtx Γ Σ C), (MkAlCtx A N U), t0, Ω1.
        rewrite (BN_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx.
        rewrite (BN_child t p _ 0 k SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx'. simpl in Hx, Hx'.
        apply HNk in Hx' as [Hx'|(q & Hq & ->)]; [done|].
        split_and!; [done|done|by eapply LetlocAt_of|by rewrite (nodeJ_at t p _ Hs)|done|done|].
        by apply ValidDesc_desc.
    - (* out of a body *)
      exfalso. shapes Hvs; simpl in Hrn; subst r; try (kill_rule Hbr).
      6: { destruct Ω1 as [A' N' U']. body_child Hvs adequacy_LetRegion. destruct HOk as (_ & HN' & _).
           rewrite (BN_child t p _ 0 k SOut _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx.
           rewrite (BN_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'. simpl in *. by rewrite HN' in Hx. }
      1: body_child Hvs adequacy_Pattern. 2: body_child Hvs adequacy_Start. 3: body_child Hvs adequacy_Tags.
      4: body_child Hvs adequacy_Field. 5: body_child Hvs adequacy_After.
      all: rewrite (BN_child t p _ 0 k SOut _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx;
        rewrite (BN_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'; simpl in *;
        apply Hx; by rewrite <-(AlCtxEq_N _ _ HOk).
    - exfalso. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Let in Hvs as (k0 & k1 & -> & _ & _ & H0 & _).
      apply ExpPrem_inv in H0 as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & HNk & _ & _).
      rewrite (BN_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx.
      rewrite (BN_child t p _ 0 k0 SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx'. simpl in *. by subst.
    - exfalso. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Let in Hvs as (k0 & k1 & -> & _ & _ & H0 & H1).
      apply ExpPrem_inv in H0 as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & _ & _ & HO0).
      apply ExpPrem_inv in H1 as (Gk1 & Ak1 & Nk1 & Uk1 & Ok1 & Hc1 & _ & _ & HN1 & _ & _).
      rewrite (BN_child t p _ 0 k0 SOut _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)) in Hx.
      rewrite (BN_child t p _ 1 k1 SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc1)) in Hx'. simpl in *.
      apply Hx. rewrite <-(AlCtxEq_N _ _ HO0). by subst.
    - exfalso. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Let in Hvs as (k0 & k1 & -> & _ & _ & _ & H1).
      apply ExpPrem_inv in H1 as (Gk1 & Ak1 & Nk1 & Uk1 & Ok1 & Hc1 & _ & _ & _ & _ & HO1).
      rewrite (BN_child t p _ 1 k1 SOut _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc1)) in Hx.
      rewrite (BN_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'. simpl in *. apply Hx. by rewrite <-(AlCtxEq_N _ _ HO1).
    - exfalso. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Case in Hvs as (_ & Hlen & _ & Hks).
      destruct (child_of_HasBnd t p i Hbi) as (s' & k & Hs' & Hk). rewrite Hs in Hs'. injection Hs' as <-. simpl in Hk.
      destruct i as [|i]; [lia|].
      destruct (lookup_lt_is_Some_2 pats i) as [pt Hpt]; [apply lookup_lt_Some in Hk; lia|].
      destruct (Hks i pt k Hpt Hk) as (_ & Hp).
      apply PatPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & HNk & _ & _).
      rewrite (BN_at t p _ SIn _ _ _ _ _ Hs eq_refl) in Hx.
      rewrite (BN_child t p _ (S i) k SIn _ _ _ _ _ Hs Hk ltac:(by rewrite Hc)) in Hx'. simpl in *. by subst.
    - exfalso. shapes Hvs; simpl in Hrn; try discriminate.
      apply adequacy_Case in Hvs as (_ & Hlen & _ & Hks).
      destruct (child_of_HasBnd t p i Hbi) as (s' & k & Hs' & Hk). rewrite Hs in Hs'. injection Hs' as <-. simpl in Hk.
      destruct i as [|i]; [lia|].
      destruct (lookup_lt_is_Some_2 pats i) as [pt Hpt]; [apply lookup_lt_Some in Hk; lia|].
      destruct (Hks i pt k Hpt Hk) as (_ & Hp).
      apply PatPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & _ & _ & HOk).
      rewrite (BN_child t p _ (S i) k SOut _ _ _ _ _ Hs Hk ltac:(by rewrite Hc)) in Hx.
      rewrite (BN_at t p _ SOut _ _ _ _ _ Hs eq_refl) in Hx'. simpl in *. apply Hx. by rewrite <-(AlCtxEq_N _ _ HOk).
  Qed.
End nstep.

(** ** [Θ] grows along a derivation *)

Section theta.
  Context {DD : Decls} {FD : list FunDecl}.

  Lemma ExpPrem_judg_theta Θ PG PA PN PU e t PO c : ExpPrem Θ PG PA PN PU e t PO c → judg_theta c = Θ.
  Proof. intros (? & ? & ? & ? & ? & -> & _)%ExpPrem_inv. done. Qed.
  Lemma PatPrem_judg_theta Θ s PG PA PN PU p t PO c : PatPrem Θ s PG PA PN PU p t PO c → judg_theta c = Θ.
  Proof. intros (? & ? & ? & ? & ? & -> & _)%PatPrem_inv. done. Qed.

  (** A child of an expression or clause node is read at the node's [Θ], or
      at T-LetRegion's [Θ[R ↦ τ]] with [R ∉ dom Θ]. *)
  Lemma child_theta_sub lab ks i k :
    TValid DD FD (RNode lab ks) → IsExpOrPat (lconcl lab) → ks !! i = Some k →
    judg_theta (lconcl lab) ⊆ judg_theta (tconcl k).
  Proof.
    intros Hv HE Hk. shapes Hv; simpl in HE |- *; try done.
    - apply adequacy_Var in Hv as [_ ->]. done.
    - apply adequacy_ConcLoc in Hv as [_ ->]. done.
    - apply adequacy_App in Hv as (_ & Hlen & Hks).
      destruct (lookup_lt_is_Some_2 args i) as [v Hvi]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
      destruct (Hks i v k Hvi Hk) as (_ & a & l' & _ & _ & Hp). by rewrite (ExpPrem_judg_theta _ _ _ _ _ _ _ _ _ Hp).
    - apply adequacy_Data in Hv as (_ & Hlen & Hks).
      destruct (lookup_lt_is_Some_2 args i) as [v Hvi]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
      destruct (Hks i v k Hvi Hk) as (_ & H1 & H2). destruct (decide (i < num_factored τs (lty_ty t0))) as [Hi|Hi].
      + destruct (H1 Hi) as (? & _ & Hp). by rewrite (ExpPrem_judg_theta _ _ _ _ _ _ _ _ _ Hp).
      + destruct (H2 ltac:(lia)) as (? & _ & Hp). by rewrite (ExpPrem_judg_theta _ _ _ _ _ _ _ _ _ Hp).
    - apply adequacy_Let in Hv as (k0 & k1 & -> & _ & _ & H0 & H1).
      destruct i as [|[|i]]; simpl in Hk; injection Hk as <- || done;
        [by rewrite (ExpPrem_judg_theta _ _ _ _ _ _ _ _ _ H0)|by rewrite (ExpPrem_judg_theta _ _ _ _ _ _ _ _ _ H1)].
    - apply adequacy_Pattern in Hv as (_ & k0 & -> & _ & Hp). destruct i as [|i]; simpl in Hk; [|done].
      injection Hk as <-. by rewrite (ExpPrem_judg_theta _ _ _ _ _ _ _ _ _ Hp).
    - apply adequacy_Case in Hv as (_ & Hlen & (k0 & Hk0 & _ & Hp0) & Hks). destruct i as [|i].
      + rewrite Hk0 in Hk. injection Hk as <-. by rewrite (ExpPrem_judg_theta _ _ _ _ _ _ _ _ _ Hp0).
      + destruct (lookup_lt_is_Some_2 pats i) as [pt Hpt]; [apply lookup_lt_Some in Hk; lia|].
        destruct (Hks i pt k Hpt Hk) as (_ & Hp). by rewrite (PatPrem_judg_theta _ _ _ _ _ _ _ _ _ _ Hp).
    - apply adequacy_Start in Hv as (_ & k0 & -> & _ & Hp). destruct i as [|i]; simpl in Hk; [|done].
      injection Hk as <-. by rewrite (ExpPrem_judg_theta _ _ _ _ _ _ _ _ _ Hp).
    - apply adequacy_Tags in Hv as (_ & k0 & -> & _ & Hp). destruct i as [|i]; simpl in Hk; [|done].
      injection Hk as <-. by rewrite (ExpPrem_judg_theta _ _ _ _ _ _ _ _ _ Hp).
    - apply adequacy_Field in Hv as (_ & k0 & -> & _ & Hp). destruct i as [|i]; simpl in Hk; [|done].
      injection Hk as <-. by rewrite (ExpPrem_judg_theta _ _ _ _ _ _ _ _ _ Hp).
    - apply adequacy_After in Hv as (_ & k0 & -> & _ & Hp). destruct i as [|i]; simpl in Hk; [|done].
      injection Hk as <-. by rewrite (ExpPrem_judg_theta _ _ _ _ _ _ _ _ _ Hp).
    - destruct Ω1 as [A' N' U']. apply adequacy_LetRegion in Hv as (Hr & k0 & -> & _ & Hp).
      destruct i as [|i]; simpl in Hk; [|done]. injection Hk as <-.
      rewrite (ExpPrem_judg_theta _ _ _ _ _ _ _ _ _ Hp). simpl in Hr. destruct Hr as (H1 & _).
      by apply insert_subseteq.
  Qed.

  Theorem theta_grows t p lab :
    TValid DD FD t → IsExpOrPat (tconcl t) → label_at t p = Some lab → judg_theta (tconcl t) ⊆ judg_theta (lconcl lab).
  Proof.
    revert t. induction p as [|i p IH]; intros [lab0 ks] Hv HE Hl.
    - unfold label_at in Hl. simpl in Hl. by injection Hl as <-.
    - unfold label_at in Hl. simpl in Hl. destruct (ks !! i) as [k|] eqn:Hk; [|done]. simpl in Hl.
      etrans; [exact (child_theta_sub lab0 ks i k Hv HE Hk)|].
      apply (IH k); [by eapply TValid_child| |unfold label_at; by rewrite Hl].
      eapply (TValid_child_expclause (DD := DD) (FD := FD)) in Hk; [|exact Hv|exact HE]. unfold tconcl in Hk |- *.
      destruct (lconcl (rlabel k)); done.
  Qed.

  Lemma nodeJ_theta t p Θ G Ω τ Ω' : nodeJ t p = Some (Θ, G, Ω, τ, Ω') → ∃ lab, label_at t p = Some lab ∧ judg_theta (lconcl lab) = Θ.
  Proof.
    unfold nodeJ. destruct (label_at t p) as [lab|]; simpl; [|done]. intros Hj. exists lab. split; [done|].
    destruct (lconcl lab) as [j|j| |]; simpl in Hj; try done; by injection Hj as <- _ _ _ _.
  Qed.
End theta.

(** ** Ranks, and least and greatest elements of finite lists *)

Lemma Flow_rank t b1 b2 : Flow t b1 b2 → rank t b1 ≤ rank t b2.
Proof. intros (_ & _ & H). by apply rtc_rank. Qed.

Lemma Flow_rank_lt t b1 b2 : Flow t b1 b2 → b1 ≠ b2 → rank t b1 < rank t b2.
Proof.
  intros (_ & _ & H) Hne. apply rtc_inv in H as [->|(z & Hz & Hzr)]; [done|].
  pose proof (Gen_rank t _ _ Hz). pose proof (rtc_rank t _ _ Hzr). lia.
Qed.

Lemma Flow_of_Gen t b1 b2 : Gen t b1 b2 → Flow t b1 b2.
Proof. intros H. destruct (Gen_BndIn t _ _ H). split_and!; [done|done|by apply rtc_once]. Qed.

Lemma Flow_Gen_r t b1 b2 b3 : Flow t b1 b2 → Gen t b2 b3 → Flow t b1 b3.
Proof. intros H1 H2. eapply Flow_trans; [exact H1|by apply Flow_of_Gen]. Qed.

Lemma list_argmax {A} (f : A → nat) (L : list A) x : x ∈ L → ∃ m, m ∈ L ∧ ∀ y, y ∈ L → f y ≤ f m.
Proof.
  intros Hx. destruct L as [|a L]; [by apply elem_of_nil in Hx|]. clear x Hx.
  induction L as [|b L IH] in a |- *.
  - exists a. split; [by left|]. intros y ->%elem_of_list_singleton. done.
  - destruct (IH b) as (m & Hm & Hmax). destruct (decide (f a ≤ f m)).
    + exists m. split; [by right|]. intros y [->|Hy]%elem_of_cons; [done|by apply Hmax].
    + exists a. split; [by left|]. intros y [->|Hy]%elem_of_cons; [done|]. specialize (Hmax y Hy). lia.
Qed.

Lemma list_argmin {A} (f : A → nat) (L : list A) x : x ∈ L → ∃ m, m ∈ L ∧ ∀ y, y ∈ L → f m ≤ f y.
Proof.
  intros Hx. destruct L as [|a L]; [by apply elem_of_nil in Hx|]. clear x Hx.
  induction L as [|b L IH] in a |- *.
  - exists a. split; [by left|]. intros y ->%elem_of_list_singleton. done.
  - destruct (IH b) as (m & Hm & Hmin). destruct (decide (f m ≤ f a)).
    + exists m. split; [by right|]. intros y [->|Hy]%elem_of_cons; [done|by apply Hmin].
    + exists a. split; [by left|]. intros y [->|Hy]%elem_of_cons; [done|]. specialize (Hmin y Hy). lia.
Qed.

(** ** Branches *)

Section branch.
  Context {DD : Decls} {FD : list FunDecl}.

  Lemma branch_mem t S b : Branch t S → BndIn t b → (∀ w, w ∈ S → Comparable t b w) → b ∈ S.
  Proof. intros [_ Hmax] Hb Hc. by apply Hmax. Qed.

  (** A branch member strictly after another has an immediate predecessor
      on the branch, at or after the first. *)
  Theorem branch_pred t S b c :
    Branch t S → b ∈ S → c ∈ S → Flow t b c → b ≠ c → ∃ c', c' ∈ S ∧ Flow t b c' ∧ Gen t c' c.
  Proof.
    intros HS Hb Hc Hbc Hne. pose proof HS as [[HSin HScmp] _].
    set (L := filter (λ d, Flow t b d ∧ Flow t d c ∧ d ≠ c) S).
    assert (HbL : b ∈ L) by (apply elem_of_list_filter; split_and!; [by apply Flow_refl, HSin|done|done|done]).
    destruct (list_argmax (rank t) L b HbL) as (m & HmL & Hmax).
    apply elem_of_list_filter in HmL as ((Hbm & Hmc & Hmne) & HmS).
    pose proof Hmc as (_ & _ & Hmc').
    apply rtc_inv in Hmc' as [?|(z & Hmz & Hzc)]; [done|].
    destruct (Gen_BndIn t _ _ Hmz) as [_ Hzb].
    assert (Hzc' : Flow t z c) by (split_and!; [done|by apply HSin|done]).
    assert (Hzm : rank t m < rank t z) by (by apply Gen_rank).
    assert (HzS : z ∈ S).
    { apply (branch_mem t S z HS Hzb). intros w Hw.
      destruct (HScmp w m Hw HmS) as [Hwm|Hmw].
      - right. by eapply Flow_Gen_r.
      - destruct (HScmp w c Hw Hc) as [Hwc|Hcw].
        + destruct (decide (w = c)) as [->|Hwc'].
          * by left.
          * assert (HwL : w ∈ L).
            { apply elem_of_list_filter. split_and!; [by eapply Flow_trans|done|done|done]. }
            pose proof (Hmax w HwL). destruct (decide (m = w)) as [<-|Hmw'].
            -- right. by apply Flow_of_Gen.
            -- pose proof (Flow_rank_lt t _ _ Hmw Hmw'). lia.
        + left. by eapply Flow_trans. }
    destruct (decide (z = c)) as [->|Hzne].
    - exists m. split_and!; [done|done|done].
    - exfalso. assert (HzL : z ∈ L).
      { apply elem_of_list_filter. split_and!; [by eapply Flow_Gen_r|done|done|done]. }
      pose proof (Hmax z HzL). lia.
  Qed.

  (** A boundary below [q] is a boundary of [q]'s subtree. *)
  Lemma HasBnd_unlift t q s r : subtree_at t q = Some s → HasBnd t q → HasBnd t (q ++ r) → HasBnd s r.
  Proof.
    intros Hs Hq [(lab & Hl & He) Hro]. rewrite (label_at_app t q s r Hs) in Hl. split; [by exists lab|].
    destruct (decide (r = [])) as [->|Hne]; [done|]. by rewrite <-(role_at_app t q s r Hs Hne).
  Qed.

  (** Every boundary of a subtree with boundaries lies between its input
      and output (lem:uenv-flow-facts 3, at an inner node). *)
  Theorem sandwich_at t q b :
    TValid DD FD t → ClauseComplete t → HasBnd t q → BndIn t b → q `prefix_of` b_addr b →
    Flow t (MkBnd q SIn) b ∧ Flow t b (MkBnd q SOut).
  Proof.
    intros Hv Hcc Hq Hb [r Hr]. destruct b as [a sd]. simpl in Hr. subst a.
    destruct (HasBnd_JStat t q Hq) as (s & _ & _ & _ & _ & _ & Hs & _).
    assert (Hvs : TValid DD FD s) by (by eapply TValid_subtree).
    assert (Hccs : ClauseComplete s) by (by eapply ClauseComplete_subtree).
    assert (HEs : ExpClause (tconcl s)).
    { destruct Hq as [(lab & Hl & He) _]. unfold label_at in Hl. rewrite Hs in Hl. by injection Hl as <-. }
    assert (Hbs : BndIn s (MkBnd r sd)) by (exact (HasBnd_unlift t q s r Hs Hq Hb)).
    destruct (sandwich (DD := DD) (FD := FD) s Hvs Hccs HEs (MkBnd r sd) Hbs) as [H1 H2].
    apply (Flow_lift t q s _ _ Hs Hq) in H1, H2. unfold lift in H1, H2. simpl in H1, H2.
    rewrite app_nil_r in H1, H2. by split.
  Qed.

  (** The root's output belongs to every branch. *)
  Lemma branch_root_out t S :
    TValid DD FD t → ClauseComplete t → ExpClause (tconcl t) → Branch t S → MkBnd [] SOut ∈ S.
  Proof.
    intros Hv Hcc HE HS. apply (branch_mem t S _ HS); [by apply HasBnd_root|].
    intros w Hw. right. apply (sandwich (DD := DD) (FD := FD) t Hv Hcc HE w). by apply HS.
  Qed.

  (** A branch holding a boundary of a subtree with boundaries holds the
      subtree's input, and its output. *)
  Theorem branch_in_mem t S q c :
    TValid DD FD t → ClauseComplete t → Branch t S → HasBnd t q → c ∈ S → q `prefix_of` b_addr c →
    MkBnd q SIn ∈ S.
  Proof.
    intros Hv Hcc HS Hq Hc Hqc. pose proof HS as [[HSin HScmp] _].
    destruct (sandwich_at t q c Hv Hcc Hq (HSin c Hc) Hqc) as [Hic _].
    apply (branch_mem t S _ HS); [done|]. intros w Hw.
    destruct (HScmp w c Hw Hc) as [Hwc|Hcw].
    - destruct (decide (q `prefix_of` b_addr w)) as [Hqw|Hqw].
      + left. by apply (sandwich_at t q w Hv Hcc Hq (HSin w Hw) Hqw).
      + pose proof Hwc as (Hw' & _ & Hwc'). destruct (rtc_enter t q _ _ Hwc' Hqw Hqc) as (b' & Hwb & Hbq & _).
        right. split_and!; [done|done|]. by eapply rtc_r.
    - left. by eapply Flow_trans.
  Qed.

  Theorem branch_out_mem t S q c :
    TValid DD FD t → ClauseComplete t → Branch t S → HasBnd t q → c ∈ S → q `prefix_of` b_addr c →
    MkBnd q SOut ∈ S.
  Proof.
    intros Hv Hcc HS Hq Hc Hqc. pose proof HS as [[HSin HScmp] _].
    destruct (sandwich_at t q c Hv Hcc Hq (HSin c Hc) Hqc) as [_ Hco].
    apply (branch_mem t S _ HS); [done|]. intros w Hw.
    destruct (HScmp w c Hw Hc) as [Hwc|Hcw].
    - right. by eapply Flow_trans.
    - destruct (decide (q `prefix_of` b_addr w)) as [Hqw|Hqw].
      + right. by apply (sandwich_at t q w Hv Hcc Hq (HSin w Hw) Hqw).
      + pose proof Hcw as (_ & Hw' & Hcw'). destruct (rtc_exit t q _ _ Hcw' Hqc Hqw) as (b' & _ & Hqb & Hbw).
        left. split_and!; [done|done|]. by eapply rtc_l.
  Qed.
End branch.

(** ** lem:nonreintro *)

Section nonreintro.
  Context {DD : Decls} {FD : list FunDecl}.

  (** A pending location absent at a branch boundary stays absent along the
      branch while a location on its atom occurs in the six static
      components (lem:nursery (1) with lem:pinned, edge by edge). *)
  Theorem nonreintro_core t S b b' x :
    TValid DD FD t → Branch t S → b ∈ S → x ∉ BN t b →
    (∀ c, c ∈ S → Flow t b c → Flow t c b' → BOcc t c (NAtom (loc_atom x))) →
    ∀ c, c ∈ S → Flow t b c → Flow t c b' → x ∉ BN t c.
  Proof.
    intros Hv HS Hb Hx Hocc c. remember (rank t c) as n eqn:Hn. revert c Hn.
    induction n as [n IH] using lt_wf_ind. intros c -> Hc Hbc Hcb'.
    destruct (decide (b = c)) as [<-|Hne]; [done|].
    destruct (branch_pred t S b c HS Hb Hc Hbc Hne) as (c' & Hc' & Hbc' & Hg).
    assert (Hc'b' : Flow t c' b') by (eapply Flow_trans; [by apply Flow_of_Gen|done]).
    pose proof (IH (rank t c') ltac:(by apply Gen_rank) c' eq_refl Hc' Hbc' Hc'b') as Hx'.
    intros Hxc. destruct (Gen_N_step t c' c x Hv Hg Hx' Hxc) as (p & l & le & Θ & G & Ω & τ & Ω' & -> & -> & _ & Hj & Hat & Hfr & _).
    pose proof (Hocc _ Hc' Hbc' Hc'b') as Ho. unfold BOcc in Ho. simpl in Ho. rewrite Hj in Ho. simpl in Ho.
    rewrite Hat in Ho. by apply (FreshCtx_not_static _ _ _ Hfr).
  Qed.

  (** lem:nonreintro, at the source's hypotheses (clause-completeness,
      [b' ∈ β] and [b ⪯ b'] unused). *)
  Corollary lem_nonreintro t S b b' x :
    TValid DD FD t → ClauseComplete t → Branch t S → b ∈ S → b' ∈ S → Flow t b b' → x ∉ BN t b →
    (∀ c, c ∈ S → Flow t b c → Flow t c b' → BOcc t c (NAtom (loc_atom x))) →
    ∀ c, c ∈ S → Flow t b c → Flow t c b' → x ∉ BN t c.
  Proof. intros Hv _ HS Hb _ _ Hx Hocc. by apply (nonreintro_core t S b b' x Hv HS Hb Hx Hocc). Qed.

  (** Along any flow, a location on an atom no [letloc] of the tree binds
      can only leave [N]. *)
  Theorem pending_back t u v x :
    TValid DD FD t → Flow t u v → x ∈ BN t v → (∀ p l le, LetlocAt t p l le → loc_atom l ≠ loc_atom x) →
    x ∈ BN t u.
  Proof.
    intros Hv (_ & _ & H) Hx Hno. induction H as [a|a b c Hab Hbc IH]; [done|].
    specialize (IH Hx). destruct (decide (x ∈ BN t a)) as [?|Hxa]; [done|].
    destruct (Gen_N_step t a b x Hv Hab Hxa IH) as (p & l & le & _ & _ & _ & _ & _ & _ & _ & Hl & _ & Hat & _).
    exfalso. by apply (Hno p l le Hl).
  Qed.
End nonreintro.

(** ** The first loss along a branch, and lem:claim-removal-branch *)

Lemma rname_Consumes t p x : Consumes t p x → rname_at t p = Some NDataR.
Proof. intros ((s & τs & Ls & Ls' & Hs & Hr) & _). unfold rname_at, label_at. rewrite Hs. simpl. by rewrite Hr. Qed.

(** A T-DataConstructor's input leads only to its output. *)
Lemma Gen_from_in_data t q z : Gen t (MkBnd q SIn) z → rname_at t q = Some NDataR → z = MkBnd q SOut.
Proof.
  intros H Hr. inversion H as [p r Hr' Hos Hb|p r Hr' Hbr Hb Hb0|p r Hr' Hbr Hb Hb0|p Hr' Hb Hb0|p Hr' Hb0 Hb1
    |p Hr' Hb Hb1|p i Hr' Hi Hb Hbi|p i Hr' Hi Hb Hbi]; subst; try done.
  - rewrite Hr in Hr'. injection Hr' as <-. repeat destruct Hbr as [Hbr|Hbr]; discriminate.
  - congruence.
  - congruence.
Qed.

(** The two ways a member of [U] can disappear (no hypothesis on the
    position): a consumer, or a T-LetRegion masking it. *)
Definition ConsumesOn (t : rtree TLabel) (S : list Bnd) (x : Loc) (c : NodeAddr) : Prop :=
  Consumes t c x ∧ MkBnd c SIn ∈ S ∧ MkBnd c SOut ∈ S.
Definition MasksOn (t : rtree TLabel) (S : list Bnd) (x : Loc) (c : NodeAddr) : Prop :=
  Masks t c x ∧ MkBnd (c ++ [0]) SOut ∈ S ∧ MkBnd c SOut ∈ S.

Section first.
  Context {DD : Decls} {FD : list FunDecl}.

  (** The first boundary of the branch, at or after [b], where [x] is no
      longer in [U], and the edge into it. *)
  Lemma first_loss t S b x :
    TValid DD FD t → ClauseComplete t → ExpClause (tconcl t) → Branch t S → b ∈ S →
    x ∈ BU t b → x ∉ BU t (MkBnd [] SOut) →
    ∃ c' d0, c' ∈ S ∧ d0 ∈ S ∧ Gen t c' d0 ∧ Flow t b c' ∧ x ∈ BU t c' ∧ x ∉ BU t d0 ∧
      ∀ d, d ∈ S → Flow t b d → x ∉ BU t d → rank t d0 ≤ rank t d.
  Proof.
    intros Hv Hcc HE HS Hb Hx Hout. pose proof HS as [[HSin _] _].
    pose proof (branch_root_out t S Hv Hcc HE HS) as Hro.
    assert (Hbo : Flow t b (MkBnd [] SOut)) by (apply (sandwich (DD := DD) (FD := FD) t Hv Hcc HE b); by apply HSin).
    set (F := filter (λ d, Flow t b d ∧ x ∉ BU t d) S).
    assert (HroF : MkBnd [] SOut ∈ F) by (apply elem_of_list_filter; split_and!; done).
    destruct (list_argmin (rank t) F _ HroF) as (d0 & Hd0F & Hmin).
    apply elem_of_list_filter in Hd0F as ((Hbd0 & Hxd0) & Hd0S).
    assert (Hne : b ≠ d0) by (intros <-; done).
    destruct (branch_pred t S b d0 HS Hb Hd0S Hbd0 Hne) as (c' & Hc'S & Hbc' & Hg).
    exists c', d0. split_and!; [done|done|done|done| |done|].
    - destruct (decide (x ∈ BU t c')) as [?|Hxc']; [done|]. exfalso.
      assert (Hc'F : c' ∈ F) by (apply elem_of_list_filter; split_and!; done).
      pose proof (Hmin c' Hc'F). pose proof (Gen_rank t _ _ Hg). lia.
    - intros d Hd Hbd Hxd. apply Hmin. apply elem_of_list_filter. split_and!; done.
  Qed.

  (** lem:claim-removal-branch: every branch through [b] holds a consumer
      of [x] after [b], or a T-LetRegion masking it after [b]. *)
  Theorem lem_claim_removal_branch t S b x :
    TValid DD FD t → ClauseComplete t → ExpClause (tconcl t) → Branch t S → b ∈ S →
    x ∈ BU t b → x ∉ BU t (MkBnd [] SOut) →
    (∃ c, ConsumesOn t S x c ∧ Flow t b (MkBnd c SIn)) ∨
    (∃ c, MasksOn t S x c ∧ Flow t b (MkBnd (c ++ [0]) SOut)).
  Proof.
    intros Hv Hcc HE HS Hb Hx Hout.
    destruct (first_loss t S b x Hv Hcc HE HS Hb Hx Hout) as (c' & d0 & Hc' & Hd0 & Hg & Hbc' & Hxc' & Hxd0 & _).
    destruct (Gen_U_step t c' d0 x Hv Hg Hxc' Hxd0) as [(p & -> & -> & Hc)|(p & -> & -> & Hm)].
    - left. exists p. split; [split_and!; done|done].
    - right. exists p. split; [split_and!; done|done].
  Qed.

  (** A masked location is a root of a region outside the root's [Θ]. *)
  Lemma Masks_region t p x :
    TValid DD FD t → IsExpOrPat (tconcl t) → Masks t p x →
    ∃ R, loc_pos x = MkPos R [] ∧ judg_theta (tconcl t) !! R = None.
  Proof.
    intros Hv HE (_ & _ & _ & lab & Θ & G & Ω & e & τa & τ & Ω' & R & Hl & Hc & HR & Hpos). exists R. split; [done|].
    pose proof (theta_grows t p lab Hv HE Hl) as Hsub. rewrite Hc in Hsub. simpl in Hsub.
    destruct (judg_theta (tconcl t) !! R) as [τR|] eqn:HR'; [|done].
    rewrite (lookup_weaken _ _ _ _ HR' Hsub) in HR. done.
  Qed.

  Lemma ExpClause_ExpOrPat J : ExpClause J → IsExpOrPat J.
  Proof. by destruct J. Qed.

  (** The last sentence of lem:claim-removal-branch: at a position whose
      region the root's [Θ] types, or whose path is not empty, the consumer
      alternative holds. *)
  Corollary lem_claim_removal_branch_dom t S b x :
    TValid DD FD t → ClauseComplete t → ExpClause (tconcl t) → Branch t S → b ∈ S →
    x ∈ BU t b → x ∉ BU t (MkBnd [] SOut) →
    is_Some (judg_theta (tconcl t) !! pos_region (loc_pos x)) ∨ pos_path (loc_pos x) ≠ [] →
    ∃ c, ConsumesOn t S x c ∧ Flow t b (MkBnd c SIn).
  Proof.
    intros Hv Hcc HE HS Hb Hx Hout Hreg.
    destruct (lem_claim_removal_branch t S b x Hv Hcc HE HS Hb Hx Hout) as [?|(c & (Hm & _) & _)]; [done|].
    exfalso. destruct (Masks_region t c x Hv (ExpClause_ExpOrPat _ HE) Hm) as (R & Hpos & HR).
    rewrite Hpos in Hreg. simpl in Hreg. destruct Hreg as [[τR Hτ]|Hp]; [congruence|done].
  Qed.

  (** cor:claim-removal-reader-first: the consumers of [x] on the branch at
      or after [b] have a least input boundary [In(C)], and [x ∈ U] all the
      way from [b] to it. *)
  Theorem cor_claim_removal_reader_first t S b x :
    TValid DD FD t → ClauseComplete t → ExpClause (tconcl t) → Branch t S → b ∈ S →
    x ∈ BU t b → x ∉ BU t (MkBnd [] SOut) →
    is_Some (judg_theta (tconcl t) !! pos_region (loc_pos x)) ∨ pos_path (loc_pos x) ≠ [] →
    ∃ c, ConsumesOn t S x c ∧ Flow t b (MkBnd c SIn) ∧
      (∀ c', ConsumesOn t S x c' → Flow t b (MkBnd c' SIn) → Flow t (MkBnd c SIn) (MkBnd c' SIn)) ∧
      ∀ d, d ∈ S → Flow t b d → Flow t d (MkBnd c SIn) → x ∈ BU t d.
  Proof.
    intros Hv Hcc HE HS Hb Hx Hout Hreg. pose proof HS as [[HSin HScmp] _].
    destruct (first_loss t S b x Hv Hcc HE HS Hb Hx Hout) as (c' & d0 & Hc' & Hd0 & Hg & Hbc' & Hxc' & Hxd0 & Hmin).
    destruct (Gen_U_step t c' d0 x Hv Hg Hxc' Hxd0) as [(p & -> & -> & Hc)|(p & -> & -> & Hm)].
    2: { exfalso. destruct (Masks_region t p x Hv (ExpClause_ExpOrPat _ HE) Hm) as (R & Hpos & HR).
         rewrite Hpos in Hreg. simpl in Hreg. destruct Hreg as [[τR Hτ]|Hp]; [congruence|done]. }
    assert (Hio : rank t (MkBnd p SIn) < rank t (MkBnd p SOut)) by (by apply Gen_rank).
    exists p. split_and!.
    - split_and!; done.
    - done.
    - intros c'' (Hc'' & Hi'' & Ho'') Hb''.
      destruct (HScmp _ _ Hc' Hi'') as [?|Hrev]; [done|].
      destruct (decide (MkBnd c'' SIn = MkBnd p SIn)) as [Heq|Hne'].
      { rewrite Heq. apply Flow_refl. by apply HSin. }
      exfalso. pose proof Hrev as (_ & _ & Hrev').
      apply rtc_inv in Hrev' as [?|(z & Hz & Hzr)]; [done|].
      pose proof (Gen_from_in_data t c'' z Hz (rname_Consumes t c'' x Hc'')) as Hzeq. subst z.
      assert (Hor : Flow t (MkBnd c'' SOut) (MkBnd p SIn)) by (split_and!; [by apply HSin|by apply HSin|done]).
      pose proof (Hmin _ Ho'' (Flow_Gen_r t _ _ _ Hb'' Hz) (proj2 (proj2 Hc''))) as H1.
      pose proof (Flow_rank t _ _ Hor). lia.
    - intros d Hd Hbd Hdc. destruct (decide (x ∈ BU t d)) as [?|Hxd]; [done|]. exfalso.
      pose proof (Hmin d Hd Hbd Hxd). pose proof (Flow_rank t _ _ Hdc). lia.
  Qed.

  (** The introducing rules put their own location in their output [U]. *)
  Definition IntroAt (t : rtree TLabel) (p : NodeAddr) (l : Loc) : Prop :=
    ∃ lab j, label_at t p = Some lab ∧ lconcl lab = JExp j ∧ lty_loc (ej_t j) = l ∧
      ((∃ τs Ls Ls', lrule lab = RData τs Ls Ls') ∨ (∃ ts xs ef, lrule lab = RApp ts xs ef)).

  Lemma IntroAt_out t p l : TValid DD FD t → IntroAt t p l → l ∈ BU t (MkBnd p SOut).
  Proof.
    intros Hv (lab & j & Hl & Hj & Hlj & Hr). unfold label_at in Hl.
    destruct (subtree_at t p) as [s|] eqn:Hs; [|done]. injection Hl as Hl.
    pose proof (TValid_subtree _ _ _ Hv Hs) as Hvs. destruct s as [lab' ks]. simpl in Hl. subst lab'.
    unfold BU. simpl. rewrite (nodeJ_at t p _ Hs). unfold tconcl. simpl. rewrite Hj. simpl.
    destruct lab as [r J]. simpl in *. subst J.
    destruct j as [Θ [Γ Σ C] [A N U] e τ [A' N' U']]. simpl in *. subst l.
    destruct Hr as [(τs & Ls & Ls' & ->)|(ts & xs & ef & ->)].
    - destruct e as [| | K l0 args| | | |]; try (apply TValid_adequacy in Hvs as [Hr _]; unfold RuleConcl in Hr;
        simpl in Hr; contradiction).
      apply adequacy_Data in Hvs as (Hr & _). simpl in Hr. destruct Hr as (D1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
        & _ & _ & _ & _ & _ & _ & _ & D20). apply D20. right. done.
    - destruct e as [|fn locs args| | | | |]; try (apply TValid_adequacy in Hvs as [Hr _]; unfold RuleConcl in Hr;
        simpl in Hr; contradiction).
      apply adequacy_App in Hvs as (Hr & _). simpl in Hr.
      destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ->). set_solver.
  Qed.

  (** cor:claim-removal-nominated. *)
  Corollary cor_claim_removal_nominated t S p l :
    TValid DD FD t → ClauseComplete t → ExpClause (tconcl t) → IntroAt t p l → l ∉ BU t (MkBnd [] SOut) →
    is_Some (judg_theta (tconcl t) !! pos_region (loc_pos l)) ∨ pos_path (loc_pos l) ≠ [] →
    Branch t S → MkBnd p SIn ∈ S →
    ∃ c, ConsumesOn t S l c ∧ Flow t (MkBnd p SOut) (MkBnd c SIn).
  Proof.
    intros Hv Hcc HE Hi Hout Hreg HS Hin. pose proof HS as [[HSin _] _].
    assert (Hpo : MkBnd p SOut ∈ S) by (eapply branch_out_mem; [done|done|done|exact (HSin _ Hin)|exact Hin|done]).
    by apply (lem_claim_removal_branch_dom t S (MkBnd p SOut) l Hv Hcc HE HS Hpo (IntroAt_out t p l Hv Hi) Hout Hreg).
  Qed.

  (** cor:claim-removal-first. *)
  Corollary cor_claim_removal_first t S p l :
    TValid DD FD t → ClauseComplete t → ExpClause (tconcl t) → IntroAt t p l → l ∉ BU t (MkBnd [] SOut) →
    is_Some (judg_theta (tconcl t) !! pos_region (loc_pos l)) ∨ pos_path (loc_pos l) ≠ [] →
    Branch t S → MkBnd p SIn ∈ S →
    ∃ c, ConsumesOn t S l c ∧ Flow t (MkBnd p SOut) (MkBnd c SIn) ∧
      (∀ c', ConsumesOn t S l c' → Flow t (MkBnd p SOut) (MkBnd c' SIn) → Flow t (MkBnd c SIn) (MkBnd c' SIn)) ∧
      ∀ d, d ∈ S → Flow t (MkBnd p SOut) d → Flow t d (MkBnd c SIn) → l ∈ BU t d.
  Proof.
    intros Hv Hcc HE Hi Hout Hreg HS Hin. pose proof HS as [[HSin _] _].
    assert (Hpo : MkBnd p SOut ∈ S) by (eapply branch_out_mem; [done|done|done|exact (HSin _ Hin)|exact Hin|done]).
    by apply (cor_claim_removal_reader_first t S (MkBnd p SOut) l Hv Hcc HE HS Hpo (IntroAt_out t p l Hv Hi) Hout Hreg).
  Qed.
End first.
