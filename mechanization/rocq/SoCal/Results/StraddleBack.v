(** * Two-position pending membership reaches the derivation input
    (lem:straddle-back)

    The Rocq counterpart of Lean's [FlowLe.pending_enters],
    [straddle_back_core], [lem_straddle_back] and [lem_straddle_back_expr]
    ([Results/StraddleBack.lean]), on the boundary sets of
    [Results.ClaimFlow] ([BN], [BOcc]).

    Setting: a valid, clause-complete derivation [t] of an expression
    judgment or of T-Pattern's clause judgment. Judgments [K] (at [pK]) and
    [K'] (at [pK']) are compared by their input boundaries: [K'] is reached
    from [K] along the threading or equal to it,
    [rtc (Gen t) (MkBnd pK SIn) (MkBnd pK' SIn)]. A value premise has no
    boundary of its own, so it reaches only itself.

    - [rtc_pending_enters]: a location absent at the first boundary of a
      path and present at the last enters across some edge of it.
    - [back_occ] (from [K'] back to [K]): along a path every judgment of
      which carries a location on [y]'s atom in its six static components,
      [y] present at the end is present at the start. An entry is a
      [letloc]'s, whose atom is fresh for its six inputs ([Gen_N_step],
      lem:nursery (1) with lem:pinned).
    - [enter_binder] (from [K] back to the root): if [y] is absent at the
      root's input and [y], [z] on one atom are present at a boundary the
      root's input reaches, one [letloc] binds that atom and both [y] and
      [z] stand at extensions of its position. [y] enters at a [letloc]
      [B], at whose input [z] is absent (freshness), so [z] enters at a
      [letloc] after [B], which is [B] ([letloc_unique], from the root
      subject's scope discipline).
    - [valprem_parent]: a judgment with no boundaries is a value premise,
      whose input [N] is its parent's, and the parent has boundaries.
    - [straddle_back_core], [lem_straddle_back] (expression judgment,
      [SinglyBoundAgainst]), [lem_straddle_back_pat] (clause judgment).

    The binder-uniqueness clause of def:singlybound is read through scope
    discipline: [letloc_unique] needs only the root subject's [s_scope].
    The hypotheses that the input [A] holds a location at [R.ε] and that
    [π ≠ π'] are the TeX's and are not needed by the proof (as in Lean): the
    no-common-prefix-binder hypothesis refuses every [letloc] form. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Decide Syntax Names Results.Names Envs Results.Envs Traversal Deriv
  Results.Deriv Chains Typing Results.Typing Coherent Results.Coherent Prepare Admission Results.Admission
  Results.AllocDomain Results.OutputAtoms Flow Results.Flow Results.CEnv Results.Nursery Results.ClaimFlow
  Results.CallDisjoint Results.BinderScope.

(** [ρ'] extends [ρ], reflexively. *)
Definition PosExt (ρ ρ' : Pos) : Prop := pos_region ρ' = pos_region ρ ∧ ∃ π1, pos_path ρ' = pos_path ρ ++ π1.

(** A location absent at the first boundary of a path and present at the
    last enters across some edge of it. *)
Lemma rtc_pending_enters t u w x :
  rtc (Gen t) u w → x ∉ BN t u → x ∈ BN t w →
  ∃ b1 b2, rtc (Gen t) u b1 ∧ Gen t b1 b2 ∧ rtc (Gen t) b2 w ∧ x ∉ BN t b1 ∧ x ∈ BN t b2.
Proof.
  intros Hr Hx Hx'.
  destruct (rtc_first_entry (Gen t) (λ b, x ∈ BN t b) u w Hr Hx Hx') as (b1 & b2 & H1 & Hg & Hb1 & Hb2 & H2).
  by exists b1, b2.
Qed.

Lemma JStat_ExpClause J Θ G Ω τ Ω' : JStat J = Some (Θ, G, Ω, τ, Ω') → ExpClause J.
Proof. destruct J; simpl; try discriminate; done. Qed.

Section straddle.
  Context {DD : Decls} {FD : list FunDecl}.

  (** ** From [K'] back to [K] *)

  (** Along a path every judgment of which carries a location on [y]'s
      atom, [y] present at the end is present at the start. *)
  Lemma back_occ t u v y :
    TValid DD FD t → rtc (Gen t) u v →
    (∀ q, rtc (Gen t) u (MkBnd q SIn) → rtc (Gen t) (MkBnd q SIn) v → BOcc t (MkBnd q SIn) (NAtom (loc_atom y))) →
    y ∈ BN t v → y ∈ BN t u.
  Proof.
    intros Hv Hr. induction Hr as [u|u z v Hg Hr IH]; intros Hocc Hy; [done|].
    assert (Hz : y ∈ BN t z).
    { apply IH; [|done]. intros q H1 H2. apply Hocc; [by eapply rtc_l|done]. }
    destruct (decide (y ∈ BN t u)) as [?|Hu]; [done|]. exfalso.
    destruct (Gen_N_step t u z y Hv Hg Hu Hz) as (p & l & le & Θ & G & Ω & τ & Ω' & -> & -> & _ & Hj & Hat & Hfr & _).
    pose proof (Hocc p ltac:(apply rtc_refl) ltac:(by eapply rtc_l)) as Ho.
    unfold BOcc in Ho. simpl in Ho. rewrite Hj in Ho. simpl in Ho.
    rewrite Hat in Ho. by apply (FreshCtx_not_static _ _ _ Hfr).
  Qed.

  (** ** Value premises *)

  (** Every node of a valid tree concluding an expression or clause
      judgment concludes one. *)
  Lemma expclause_sub p : ∀ t s, TValid DD FD t → ExpClause (tconcl t) → subtree_at t p = Some s → ExpClause (tconcl s).
  Proof.
    induction p as [|i p IH]; intros [lab ks] s Hv HE Hs; simpl in Hs.
    - by injection Hs as <-.
    - destruct (ks !! i) as [k|] eqn:Hk; simpl in Hs; [|done].
      apply (IH k s); [by eapply TValid_child|by eapply TValid_child_expclause|done].
  Qed.

  (** A value premise's input [N] is its parent's, whose subject is no value. *)
  Lemma valprem_N lab ks i k :
    TValid DD FD (RNode lab ks) → ks !! i = Some k → child_role lab i = RoleValuePrem →
    ∃ j Θk Gk Ωk τk Ωk', lconcl lab = JExp j ∧ (∀ v, ej_e j ≠ EVal v) ∧
      JStat (tconcl k) = Some (Θk, Gk, Ωk, τk, Ωk') ∧ ac_N Ωk = ac_N (ej_in j).
  Proof.
    intros Hv Hk Hrole. shapes Hv; unfold child_role in Hrole; simpl in Hrole; try discriminate; try (case_decide; discriminate).
    - (* T-App *)
      apply adequacy_App in Hv as (_ & Hlen & Hks).
      destruct (lookup_lt_is_Some_2 args i) as [v Hvi]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
      destruct (Hks i v k Hvi Hk) as (_ & a & l' & _ & _ & Hp).
      apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & HNk & _ & _).
      eexists _, _, Gk, (MkAlCtx Ak Nk Uk), _, Ok. split_and!; [done| |by rewrite Hc|simpl; congruence].
      intros v' Hv'. simpl in Hv'. discriminate.
    - (* T-DataConstructor *)
      apply adequacy_Data in Hv as (_ & Hlen & Hks).
      destruct (lookup_lt_is_Some_2 args i) as [v Hvi]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
      destruct (Hks i v k Hvi Hk) as (_ & H1 & H2).
      assert (Hp : ∃ tk, ExpPrem Θ0 (eq G0) (AEnvEq (ac_A Ω0)) (eq (ac_N Ω0)) (eq (ac_U Ω0)) (EVal v) tk
        (AlCtxEq Ω0) (tconcl k)).
      { destruct (decide (i < num_factored τs (lty_ty t0))) as [Hlt|Hge].
        - destruct (H1 Hlt) as (τj & _ & Hp). by eexists.
        - destruct (H2 ltac:(lia)) as (a & _ & Hp). by eexists. }
      destruct Hp as [tk Hp].
      apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & HNk & _ & _).
      eexists _, _, Gk, (MkAlCtx Ak Nk Uk), _, Ok. split_and!; [done| |by rewrite Hc|simpl; congruence].
      intros v' Hv'. simpl in Hv'. discriminate.
    - (* T-Case's scrutinee *)
      case_decide as Hi; [subst i|discriminate].
      apply adequacy_Case in Hv as (_ & _ & (k0 & Hk0 & _ & Hp) & _). rewrite Hk in Hk0. injection Hk0 as <-.
      apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & HNk & _ & _).
      eexists _, _, Gk, (MkAlCtx Ak Nk Uk), _, Ok. split_and!; [done| |by rewrite Hc|simpl; congruence].
      intros v' Hv'. simpl in Hv'. discriminate.
  Qed.

  (** A judgment with no boundaries is a value premise: its input [N] is
      its parent's, and the parent has boundaries. *)
  Lemma valprem_parent t pK :
    TValid DD FD t → ExpClause (tconcl t) → is_Some (label_at t pK) → ¬ HasBnd t pK →
    ∃ q, HasBnd t q ∧ BN t (MkBnd pK SIn) = BN t (MkBnd q SIn).
  Proof.
    intros Hv HE Hl Hnb. destruct pK as [|i q _] using rev_ind; [by destruct Hnb; apply HasBnd_root|].
    destruct Hl as [lab Hl]. unfold label_at in Hl. rewrite subtree_at_snoc in Hl.
    destruct (subtree_at t q) as [s|] eqn:Hs; simpl in Hl; [|done].
    destruct (rkids s !! i) as [k|] eqn:Hk; simpl in Hl; [|done].
    assert (Hsk : subtree_at t (q ++ [i]) = Some k) by (rewrite subtree_at_snoc, Hs; done).
    pose proof (expclause_sub _ t k Hv HE Hsk) as HEk.
    assert (Hrole : child_role (rlabel s) i = RoleValuePrem).
    { destruct (decide (child_role (rlabel s) i = RoleValuePrem)) as [?|Hne]; [done|]. exfalso. apply Hnb. split.
      - exists (rlabel k). split; [unfold label_at; by rewrite Hsk|exact HEk].
      - rewrite role_at_snoc. unfold label_at. rewrite Hs. simpl. intros [= ?]. done. }
    destruct s as [labs ks]. simpl in Hk, Hrole.
    destruct (valprem_N labs ks i k (TValid_subtree _ _ _ Hv Hs) Hk Hrole)
      as (j & Θk & Gk & Ωk & τk & Ωk' & Hlj & Hnv & HJk & HN).
    exists q. split.
    - apply (HasBnd_nonval t q labs j Hv); [unfold label_at; by rewrite Hs|done|done].
    - rewrite (BN_child t q _ i k SIn _ _ _ _ _ Hs Hk HJk).
      rewrite (BN_at t q _ SIn (ej_theta j) (ej_ty j) (ej_in j) (ej_t j) (ej_out j) Hs); [done|].
      unfold tconcl. simpl. by rewrite Hlj.
  Qed.

  (** ** From [K] back to the root *)

  Context (t : rtree TLabel) (Θ : Theta) (G : TyCtx) (Ω : AlCtx) (τ : LTy) (Ω' : AlCtx) (s0 : Subj).
  Context (Hv : TValid DD FD t) (Hcc : ClauseComplete t) (Hj : JStat (tconcl t) = Some (Θ, G, Ω, τ, Ω'))
    (Hs0 : jsubj (tconcl t) = Some s0) (Hsc : s_scope s0).

  Lemma root_expclause' : ExpClause (tconcl t).
  Proof. exact (JStat_ExpClause _ _ _ _ _ _ Hj). Qed.

  Lemma BN_root sd : BN t (MkBnd [] sd) = ac_N (side_ctx sd Ω Ω').
  Proof. exact (BN_at t [] t sd Θ G Ω τ Ω' (subtree_at_root t) Hj). Qed.

  (** If [y] is absent at the root's input and [y], [z] on one atom are
      present at a boundary the root's input reaches, one [letloc] binds
      that atom, at a position both extend. *)
  Lemma enter_binder c y z :
    rtc (Gen t) (MkBnd [] SIn) c → loc_atom y = loc_atom z → y ∈ BN t c → z ∈ BN t c → y ∉ BN t (MkBnd [] SIn) →
    ∃ p l le, LetlocAt t p l le ∧ loc_atom l = loc_atom y ∧ PosExt (loc_pos l) (loc_pos y) ∧
      PosExt (loc_pos l) (loc_pos z).
  Proof.
    intros Hr Hyz Hy Hz Hy0.
    destruct (rtc_pending_enters t _ _ y Hr Hy0 Hy) as (u1 & v1 & _ & Hg1 & Hv1c & Hu1 & Hv1).
    destruct (Gen_N_step t u1 v1 y Hv Hg1 Hu1 Hv1)
      as (p1 & l1 & le1 & Θ1 & G1 & Ω1 & τ1 & Ω1' & -> & -> & Hl1 & Hj1 & Ha1 & Hfr1 & Hd1).
    (* [z] is absent at the binder's input: its atom is fresh there *)
    assert (Hz1 : z ∉ BN t (MkBnd p1 SIn)).
    { unfold BN. simpl. rewrite Hj1. simpl. destruct Hfr1 as (_ & _ & _ & _ & HfN & _).
      apply (fresh_loc_notin _ _ z HfN). congruence. }
    assert (Hr1 : rtc (Gen t) (MkBnd p1 SIn) c) by (by eapply rtc_l).
    destruct (rtc_pending_enters t _ _ z Hr1 Hz1 Hz) as (u2 & v2 & _ & Hg2 & _ & Hu2 & Hv2).
    destruct (Gen_N_step t u2 v2 z Hv Hg2 Hu2 Hv2)
      as (p2 & l2 & le2 & Θ2 & G2 & Ω2 & τ2 & Ω2' & -> & -> & Hl2 & Hj2 & Ha2 & Hfr2 & Hd2).
    (* one binder *)
    destruct (LetlocAt_entry _ _ _ _ Hl1) as (lab1 & Hlab1 & He1).
    destruct (LetlocAt_entry _ _ _ _ Hl2) as (lab2 & Hlab2 & He2).
    assert (p1 = p2) as <-.
    { apply (letloc_unique (DD := DD) (FD := FD) p1 t s0 p2 lab1 lab2 l1 le1 l2 le2 Hv root_expclause' Hs0 Hsc
        Hlab1 He1 Hlab2 He2). congruence. }
    rewrite Hlab1 in Hlab2. injection Hlab2 as <-. rewrite He1 in He2. injection He2 as <- <-.
    exists p1, l1, le1. split_and!; [done|congruence|exact (ValidDesc_prefix _ _ _ _ Hd1)|exact (ValidDesc_prefix _ _ _ _ Hd2)].
  Qed.

  (** The core of lem:straddle-back, at the root's [JStat]. *)
  Theorem straddle_back_core pK pK' Lx R π π' :
    is_Some (label_at t pK) → rtc (Gen t) (MkBnd pK SIn) (MkBnd pK' SIn) →
    MkLoc Lx (MkPos R π) ∈ BN t (MkBnd pK SIn) → MkLoc Lx (MkPos R π') ∈ BN t (MkBnd pK' SIn) →
    (∀ q, rtc (Gen t) (MkBnd pK SIn) (MkBnd q SIn) → rtc (Gen t) (MkBnd q SIn) (MkBnd pK' SIn) →
       BOcc t (MkBnd q SIn) (NAtom Lx)) →
    (∀ p l le, LetlocAt t p l le → loc_atom l = Lx → ¬ (PosExt (loc_pos l) (MkPos R π) ∧ PosExt (loc_pos l) (MkPos R π'))) →
    MkLoc Lx (MkPos R π) ∈ ac_N Ω ∧ MkLoc Lx (MkPos R π') ∈ ac_N Ω.
  Proof.
    intros HK Hr Hx Hx' Hocc Hnob.
    (* from [K'] back to [K] *)
    pose proof (back_occ t _ _ (MkLoc Lx (MkPos R π')) Hv Hr Hocc Hx') as Hx'K.
    (* a boundary the root's input reaches, holding both *)
    assert (Hc : ∃ c, rtc (Gen t) (MkBnd [] SIn) c ∧ BN t (MkBnd pK SIn) = BN t c).
    { destruct (decide (HasBnd t pK)) as [Hb|Hnb].
      - exists (MkBnd pK SIn). split; [|done].
        by destruct (sandwich (DD := DD) (FD := FD) t Hv Hcc root_expclause' (MkBnd pK SIn) Hb) as [(_ & _ & H) _].
      - destruct (valprem_parent t pK Hv root_expclause' HK Hnb) as (q & Hq & HN).
        exists (MkBnd q SIn). split; [|done].
        by destruct (sandwich (DD := DD) (FD := FD) t Hv Hcc root_expclause' (MkBnd q SIn) Hq) as [(_ & _ & H) _]. }
    destruct Hc as (c & Hrc & HNc). rewrite HNc in Hx, Hx'K.
    pose proof (BN_root SIn) as H0. simpl in H0. rewrite <-H0.
    split.
    - destruct (decide (MkLoc Lx (MkPos R π) ∈ BN t (MkBnd [] SIn))) as [?|Hn]; [done|]. exfalso.
      destruct (enter_binder c (MkLoc Lx (MkPos R π)) (MkLoc Lx (MkPos R π')) Hrc eq_refl Hx Hx'K Hn) as (p & l & le & Hl & Ha & H1 & H2).
      exact (Hnob p l le Hl Ha (conj H1 H2)).
    - destruct (decide (MkLoc Lx (MkPos R π') ∈ BN t (MkBnd [] SIn))) as [?|Hn]; [done|]. exfalso.
      destruct (enter_binder c (MkLoc Lx (MkPos R π')) (MkLoc Lx (MkPos R π)) Hrc eq_refl Hx'K Hx Hn) as (p & l & le & Hl & Ha & H1 & H2).
      exact (Hnob p l le Hl Ha (conj H2 H1)).
  Qed.
End straddle.

(** ** lem:straddle-back *)

(** lem:straddle-back (Two-position pending membership reaches the
    derivation input), at an expression judgment. Let [t] be a valid,
    clause-complete derivation of [Θ; G; Ω ⊢ e : τ ⊣ Ω'], [e] satisfying
    global binder uniqueness and scope discipline against [FD] and the
    bootstrap [L_b], [R_b], and [Ω]'s [A] holding a location at [R.ε]. Let
    [K] (at [pK]) and [K'] (at [pK']) be judgments of [t], [K'] reached
    from [K] along the threading or equal to it; let [L_x^{R.π}] stand in
    [K]'s input [N] and [L_x^{R.π'}] in [K']'s, [π ≠ π']; let a location on
    [L_x] occur in one of the six static components at every judgment from
    [K] to [K']; and let no [letloc] of [t] bind [L_x] at a position of
    which both [R.π] and [R.π'] are (reflexive) extensions. Then both stand
    in [t]'s input [N]. *)
Theorem lem_straddle_back DD FD t Θ G Ω e τ Ω' Lb Rb pK pK' Lx R π π' :
  TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') → SinglyBoundAgainst e FD Lb Rb →
  (∃ l, ObsAt DD Θ (ac_A Ω) (MkPos R []) (OLoc l)) →
  is_Some (label_at t pK) → rtc (Gen t) (MkBnd pK SIn) (MkBnd pK' SIn) →
  MkLoc Lx (MkPos R π) ∈ BN t (MkBnd pK SIn) → MkLoc Lx (MkPos R π') ∈ BN t (MkBnd pK' SIn) → π ≠ π' →
  (∀ q, rtc (Gen t) (MkBnd pK SIn) (MkBnd q SIn) → rtc (Gen t) (MkBnd q SIn) (MkBnd pK' SIn) →
     BOcc t (MkBnd q SIn) (NAtom Lx)) →
  (∀ p l le, LetlocAt t p l le → loc_atom l = Lx → ¬ (PosExt (loc_pos l) (MkPos R π) ∧ PosExt (loc_pos l) (MkPos R π'))) →
  MkLoc Lx (MkPos R π) ∈ ac_N Ω ∧ MkLoc Lx (MkPos R π') ∈ ac_N Ω.
Proof.
  intros Hv Hcc Hc Hsb _ HK Hr Hx Hx' _ Hocc Hnob.
  apply (straddle_back_core (DD := DD) (FD := FD) t Θ G Ω τ Ω' (SExp e) Hv Hcc ltac:(by rewrite Hc)
    ltac:(by rewrite Hc) (SinglyBound_ScopeDisc_main _ _ _ _ Hsb) pK pK' Lx R π π' HK Hr Hx Hx' Hocc Hnob).
Qed.

(** lem:straddle-back at T-Pattern's clause judgment, the clause's binder
    uniqueness and scope discipline read as its scope discipline (Rocq has
    no clause-level [SinglyBoundAgainst]; a clause of a case expression
    satisfying it satisfies this, [SinglyBound_ScopeDisc_main] with
    [scope_case_pat]). *)
Theorem lem_straddle_back_pat DD FD t Θ sc G Ω pt τ Ω' pK pK' Lx R π π' :
  TValid DD FD t → ClauseComplete t → tconcl t = JPat (MkPJ Θ sc G Ω pt τ Ω') → ScopeDiscPat pt →
  (∃ l, ObsAt DD Θ (ac_A Ω) (MkPos R []) (OLoc l)) →
  is_Some (label_at t pK) → rtc (Gen t) (MkBnd pK SIn) (MkBnd pK' SIn) →
  MkLoc Lx (MkPos R π) ∈ BN t (MkBnd pK SIn) → MkLoc Lx (MkPos R π') ∈ BN t (MkBnd pK' SIn) → π ≠ π' →
  (∀ q, rtc (Gen t) (MkBnd pK SIn) (MkBnd q SIn) → rtc (Gen t) (MkBnd q SIn) (MkBnd pK' SIn) →
     BOcc t (MkBnd q SIn) (NAtom Lx)) →
  (∀ p l le, LetlocAt t p l le → loc_atom l = Lx → ¬ (PosExt (loc_pos l) (MkPos R π) ∧ PosExt (loc_pos l) (MkPos R π'))) →
  MkLoc Lx (MkPos R π) ∈ ac_N Ω ∧ MkLoc Lx (MkPos R π') ∈ ac_N Ω.
Proof.
  intros Hv Hcc Hc Hsc _ HK Hr Hx Hx' _ Hocc Hnob.
  apply (straddle_back_core (DD := DD) (FD := FD) t Θ G Ω τ Ω' (SPat pt) Hv Hcc ltac:(by rewrite Hc)
    ltac:(by rewrite Hc) Hsc pK pK' Lx R π π' HK Hr Hx Hx' Hocc Hnob).
Qed.
