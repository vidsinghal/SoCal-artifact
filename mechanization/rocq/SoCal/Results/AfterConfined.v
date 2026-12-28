(** * Confinement of an after-bound location atom (lem:after-confined)

    The Rocq counterpart of Lean's [Seeded], [DNode.Records],
    [after_confined_flow], [lem_after_confined] and
    [lem_after_confined_expr] ([Results/AfterConfined.lean]), on the
    boundary sets of [Results.ClaimFlow] ([BN]) and the constraint
    environments of [Results.CEnv] ([nodeC]).

    Setting: a valid, clause-complete derivation [t] of an expression
    judgment [Θ; G; Ω ⊢ e : τ ⊣ Ω'], [Ω]'s [A] of its sort at [Θ], [e]
    satisfying global binder uniqueness and scope discipline
    ([SinglyBoundAgainst]); a T-LetLoc-After node [R_f] at an actual
    address [a], binding [lf = L_f^{R.π}], read at its own [Θ_f]; its
    continuation premise [J_c] stands at [a ++ [0]], and the judgments of
    [J_c]'s subderivation at the addresses [a ++ [0] ++ r].

    - [Seeded DD Θ_f lf]: [{L_f^{R.π.π_c} | π_c ∈ paths(typeAt(τ_R, π))}],
      [τ_R = Θ_f(R)] (der:theta).
    - [after_cont]: [J_c] has boundaries; [L_f] is fresh for [R_f]'s six
      inputs; the pending locations on [L_f] at [In(J_c)] are exactly the
      seeded family.
    - [after_confined_flow]: at every boundary reached from [In(J_c)] along
      [◁], a pending location on [L_f] is seeded. An entry after [In(J_c)]
      is at a [letloc] binding [L_f] ([Gen_N_step]), which is [R_f]
      ([letloc_unique]), whose own entry edge precedes [In(J_c)].
    - [after_entry_only]: at every judgment of [t], an entry of [C] keyed on
      [L_f] is [R_f]'s own [after] entry (lem:cenv, freshness, binder
      uniqueness).
    - [Records], [Records_inN]: what a T-DataConstructor or T-App records
      at its own position stands in its input [N].
    - [lem_after_confined]: the three conclusions.

    The hypotheses used are validity, clause-completeness (to place every
    judgment of [J_c]'s subderivation after [In(J_c)], [sandwich_at]) and
    scope discipline (read from [SinglyBoundAgainst]; [letloc_unique]); the
    sort of the input [A] is the TeX's and is not needed. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Decide Syntax Names Results.Names Envs Results.Envs Traversal Deriv
  Results.Deriv Chains Typing Results.Typing Coherent Results.Coherent Prepare Admission Results.Admission
  Results.AllocDomain Results.OutputAtoms Flow Results.Flow Results.Weaken Results.CEnv Results.Nursery
  Results.ClaimFlow Results.CallDisjoint Results.BinderScope Results.NurseryExit Results.StraddleBack.

(** ** The seeded family *)

(** The locations T-LetLoc-After's where-clause adds to [N] for [lf]: on
    [lf]'s atom, at [lf]'s position extended by a path of the type there,
    read at [Θ]. *)
Definition Seeded (DD : Decls) (Θ : Theta) (lf : Loc) (x : Loc) : Prop :=
  ∃ πc, PathsAt DD Θ (loc_pos lf) πc ∧ x = MkLoc (loc_atom lf) (pos_extend (loc_pos lf) πc).

(** The seeded family in the rule's own [Desc] form. *)
Lemma Seeded_DescAt DD Θ lf x :
  Seeded DD Θ lf x ↔ ∃ q, DescAt DD Θ (loc_pos lf) q ∧ x = MkLoc (loc_atom lf) (MkPos (pos_region (loc_pos lf)) q).
Proof.
  split.
  - intros (πc & (τ & (τR & HR & Ht) & Hp) & ->). exists (pos_path (loc_pos lf) ++ πc). split; [|done].
    exists τR. split; [done|]. by exists τ, πc.
  - intros (q & (τR & HR & τ & πc & Ht & Hp & ->) & ->). exists πc. split; [|done]. exists τ. split; [|done].
    by exists τR.
Qed.

(** ** What a T-DataConstructor or T-App records *)

(** At its own position: T-DataConstructor's destination [L^ρ] (also its
    chain root [L_0 = L] and its output atom) and its chain locations
    [L_j^ρ], [1 ≤ j ≤ m]; T-App's output location. *)
Definition Records (lab : TLabel) (x : Loc) : Prop :=
  match lrule lab, lconcl lab with
  | RData _ Ls _, JExp j =>
      match ej_e j with
      | EData _ l _ => x = l ∨ ∃ a, a ∈ Ls ∧ x = MkLoc a (loc_pos l)
      | _ => False
      end
  | RApp _ _ _, JExp j => x = lty_loc (ej_t j)
  | _, _ => False
  end.

Section after.
  Context {DD : Decls} {FD : list FunDecl}.

  (** Each rule asks what it records to stand in its input [N]. *)
  Lemma Records_inN t p lab x : TValid DD FD t → label_at t p = Some lab → Records lab x → x ∈ BN t (MkBnd p SIn).
  Proof.
    intros Hv Hl Hrec. unfold label_at in Hl. destruct (subtree_at t p) as [s|] eqn:Hs; [|done]. injection Hl as <-.
    pose proof (TValid_subtree _ _ _ Hv Hs) as Hvs. destruct s as [lab ks]. simpl in Hrec.
    shapes Hvs; unfold Records in Hrec; simpl in Hrec; try contradiction.
    - (* T-App: the output location *)
      destruct G0 as [Γ Σ C], Ω0 as [A N U], Ω1 as [A' N' U'].
      apply adequacy_App in Hvs as (Hr' & _). simpl in Hr'.
      destruct Hr' as (_ & _ & _ & _ & _ & _ & _ & _ & HN & _).
      rewrite (BN_at t p _ SIn _ _ _ _ _ Hs eq_refl). simpl. by subst.
    - (* T-DataConstructor: the destination and the chain locations *)
      destruct G0 as [Γ Σ C], Ω0 as [A N U], Ω1 as [A' N' U'].
      apply adequacy_Data in Hvs as (Hr' & _). simpl in Hr'.
      destruct Hr' as (_ & _ & _ & _ & Hlen & _ & _ & _ & _ & HN & _ & HNc & _).
      rewrite (BN_at t p _ SIn _ _ _ _ _ Hs eq_refl). simpl.
      destruct Hrec as [->|(a0 & Ha & ->)]; [done|].
      apply elem_of_list_lookup_1 in Ha as [jj Hjj]. pose proof (lookup_lt_Some _ _ _ Hjj) as Hlt.
      apply (HNc (S jj) a0); [lia|lia|]. by replace (S jj - 1) with jj by lia.
  Qed.

  (** ** The node [R_f] and its continuation *)

  (** [J_c] has boundaries; [L_f] is fresh for [R_f]'s inputs; at
      [In(J_c)] the pending locations on [L_f] are the seeded family. *)
  Lemma after_cont t a Θf Gf Ωf lf tf ef τf Ωf' :
    TValid DD FD t →
    label_at t a = Some (MkTLabel RAfter (JExp (MkEJ Θf Gf Ωf (ELetLoc lf (LAfter tf) ef) τf Ωf'))) →
    HasBnd t (a ++ [0]) ∧ FreshCtx (NAtom (loc_atom lf)) Gf Ωf ∧
    ∀ x, loc_atom x = loc_atom lf → (x ∈ BN t (MkBnd (a ++ [0]) SIn) ↔ Seeded DD Θf lf x).
  Proof.
    intros Hv Hl. unfold label_at in Hl. destruct (subtree_at t a) as [s|] eqn:Hs; [|done]. injection Hl as Hl.
    pose proof (TValid_subtree _ _ _ Hv Hs) as Hvs. destruct s as [lab ks]. simpl in Hl. subst lab.
    destruct Gf as [Γ Σ C], Ωf as [A N U].
    apply adequacy_After in Hvs as (Hrule & k & -> & _ & Hp).
    simpl in Hrule. destruct Hrule as (_ & _ & _ & _ & _ & _ & _ & _ & Hfr & _).
    apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hc & _ & _ & HNk & _ & _).
    assert (Hs0 : subtree_at t (a ++ [0]) = Some k) by (rewrite subtree_at_snoc, Hs; done).
    split_and!; [| done |].
    - split.
      + exists (rlabel k). split; [unfold label_at; by rewrite Hs0|]. unfold tconcl in Hc. by rewrite Hc.
      + rewrite role_at_snoc. unfold label_at. rewrite Hs. simpl. discriminate.
    - intros x Hx. rewrite (BN_child t a _ 0 k SIn _ _ _ _ _ Hs eq_refl ltac:(by rewrite Hc)). simpl.
      rewrite Seeded_DescAt. split.
      + intros HxN. apply HNk in HxN as [HxN|H]; [|done]. exfalso.
        destruct Hfr as (_ & _ & _ & _ & HfN & _). exact (fresh_loc_notin _ _ x HfN Hx HxN).
      + intros H. apply HNk. by right.
  Qed.

  (** ** The first conclusion, along the flow order *)

  (** At every boundary reached from [In(J_c)], a pending location on
      [L_f] is seeded. *)
  Theorem after_confined_flow t Θ G Ω e τ Ω' a Θf Gf Ωf lf tf ef τf Ωf' :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') → ScopeDisc e →
    label_at t a = Some (MkTLabel RAfter (JExp (MkEJ Θf Gf Ωf (ELetLoc lf (LAfter tf) ef) τf Ωf'))) →
    ∀ b x, rtc (Gen t) (MkBnd (a ++ [0]) SIn) b → loc_atom x = loc_atom lf → x ∈ BN t b → Seeded DD Θf lf x.
  Proof.
    intros Hv Hc Hsc Hl b x Hr Hx Hxb.
    destruct (after_cont t a Θf Gf Ωf lf tf ef τf Ωf' Hv Hl) as (_ & _ & Hseed).
    destruct (decide (x ∈ BN t (MkBnd (a ++ [0]) SIn))) as [H0|H0]; [by apply Hseed|]. exfalso.
    destruct (rtc_pending_enters t _ _ x Hr H0 Hxb) as (b1 & b2 & H1 & Hg & _ & Hb1 & Hb2).
    destruct (Gen_N_step t b1 b2 x Hv Hg Hb1 Hb2) as (p & l & le & Θ1 & G1 & Ω1 & τ1 & Ω1' & -> & -> & Hll & _ & Hat & _).
    destruct (LetlocAt_entry _ _ _ _ Hll) as (lab1 & Hlab1 & He1).
    (* the binder is [R_f] *)
    assert (p = a) as ->.
    { apply (letloc_unique (DD := DD) (FD := FD) p t (SExp e) a lab1
        (MkTLabel RAfter (JExp (MkEJ Θf Gf Ωf (ELetLoc lf (LAfter tf) ef) τf Ωf'))) l le lf (LAfter tf) Hv);
        [by rewrite Hc|by rewrite Hc|exact Hsc|exact Hlab1|exact He1|exact Hl|reflexivity|congruence]. }
    (* its own entry edge would close a cycle *)
    pose proof (rtc_rank t _ _ H1). pose proof (Gen_rank t _ _ Hg). lia.
  Qed.

  (** ** Value premises *)

  (** A judgment with no boundaries is a value premise: both of its [N]s
      are its parent's input [N], and the parent has boundaries. *)
  Lemma valprem_parent_at t pK :
    TValid DD FD t → ExpClause (tconcl t) → is_Some (label_at t pK) → ¬ HasBnd t pK →
    ∃ q i, pK = q ++ [i] ∧ HasBnd t q ∧ ∀ sd, BN t (MkBnd pK sd) = BN t (MkBnd q SIn).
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
    pose proof (TValid_subtree _ _ _ Hv Hs) as Hvs.
    destruct (valprem_N labs ks i k Hvs Hk Hrole) as (j & Θk & Gk & Ωk & τk & Ωk' & Hlj & Hnv & HJk & HN).
    destruct (TValid_value_premise labs ks i k Hvs Hk Hrole) as (Θv & Gv & Ωv & v & tv & Ωv' & Hck & Heq).
    exists q, i. split_and!; [done| |].
    - apply (HasBnd_nonval t q labs j Hv); [unfold label_at; by rewrite Hs|done|done].
    - intros sd.
      rewrite (BN_at t q _ SIn (ej_theta j) (ej_ty j) (ej_in j) (ej_t j) (ej_out j) Hs);
        [|unfold tconcl; simpl; by rewrite Hlj].
      rewrite (BN_child t q _ i k sd _ _ _ _ _ Hs Hk HJk). rewrite Hck in HJk. simpl in HJk.
      injection HJk as <- <- <- <- <-. simpl. rewrite <-HN.
      destruct sd; simpl; [done|exact (AlCtxEq_N _ _ Heq)].
  Qed.

  (** ** The first conclusion, at every judgment of [J_c]'s subderivation *)

  Theorem after_confined_sub t Θ G Ω e τ Ω' a Θf Gf Ωf lf tf ef τf Ωf' :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') → ScopeDisc e →
    label_at t a = Some (MkTLabel RAfter (JExp (MkEJ Θf Gf Ωf (ELetLoc lf (LAfter tf) ef) τf Ωf'))) →
    ∀ r sd x, loc_atom x = loc_atom lf → x ∈ BN t (MkBnd (a ++ [0] ++ r) sd) → Seeded DD Θf lf x.
  Proof.
    intros Hv Hcc Hc Hsc Hl r sd x Hx Hxb.
    destruct (after_cont t a Θf Gf Ωf lf tf ef τf Ωf' Hv Hl) as (Hb0 & _ & _).
    assert (HE : ExpClause (tconcl t)) by (by rewrite Hc).
    pose proof (after_confined_flow t Θ G Ω e τ Ω' a Θf Gf Ωf lf tf ef τf Ωf' Hv Hc Hsc Hl) as Hflow.
    (* every boundary below [J_c] is reached from [In(J_c)] *)
    assert (Hreach : ∀ q sd', HasBnd t q → (a ++ [0]) `prefix_of` q → rtc (Gen t) (MkBnd (a ++ [0]) SIn) (MkBnd q sd')).
    { intros q sd' Hq Hpre. by destruct (sandwich_at t (a ++ [0]) (MkBnd q sd') Hv Hcc Hb0 Hq Hpre) as [(_ & _ & H) _]. }
    destruct (decide (HasBnd t (a ++ [0] ++ r))) as [Hb|Hnb].
    - apply (Hflow (MkBnd (a ++ [0] ++ r) sd) x); [|done|done]. apply Hreach; [done|]. exists r. by rewrite app_assoc.
    - destruct (label_at t (a ++ [0] ++ r)) as [lab|] eqn:Hlr.
      + (* a value premise: its parent's input *)
        destruct (valprem_parent_at t _ Hv HE ltac:(by rewrite Hlr) Hnb) as (q & i & Hq & Hbq & HBN).
        rewrite HBN in Hxb. apply (Hflow (MkBnd q SIn) x); [|done|done]. apply Hreach; [done|].
        destruct r as [|i' r0 _] using rev_ind.
        * exfalso. apply Hnb. by rewrite app_nil_r.
        * assert (Hq' : (a ++ [0] ++ r0) ++ [i'] = q ++ [i]) by (rewrite <-Hq; by rewrite <-!app_assoc).
          apply app_inj_tail in Hq' as [<- _]. exists r0. by rewrite app_assoc.
      + (* no judgment there *)
        exfalso. assert (Hnj : nodeJ t (a ++ [0] ++ r) = None) by (unfold nodeJ; by rewrite Hlr).
        unfold BN in Hxb. cbn [b_addr b_side] in Hxb. rewrite Hnj in Hxb. set_solver.
  Qed.

  (** ** The second conclusion *)

  (** At every judgment of [t], an entry of [C] keyed on [L_f] is [R_f]'s
      own [after] entry. *)
  Theorem after_entry_only t Θ G Ω e τ Ω' a Θf Gf Ωf lf tf ef τf Ωf' p C k le :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') → ScopeDisc e →
    label_at t a = Some (MkTLabel RAfter (JExp (MkEJ Θf Gf Ωf (ELetLoc lf (LAfter tf) ef) τf Ωf'))) →
    nodeC t p = Some C → C !! k = Some le → loc_atom k = loc_atom lf → k = lf ∧ le = LAfter tf.
  Proof.
    intros Hv Hc Hsc Hl HC Hk Hka.
    assert (H0 : JC (tconcl t) = Some (tc_C G)) by (by rewrite Hc).
    destruct (cenv_decomp p t (tc_C G) C Hv H0 HC k le Hk) as [Hr|(a0 & r & lab0 & -> & Hl0 & He0)].
    - (* a root entry stands at [R_f]'s input, against its freshness *)
      exfalso. destruct (after_cont t a Θf Gf Ωf lf tf ef τf Ωf' Hv Hl) as (_ & Hfr & _).
      assert (HCa : nodeC t a = Some (tc_C Gf)) by (unfold nodeC; by rewrite Hl).
      pose proof (cenv_mono a t (tc_C G) (tc_C Gf) Hv H0 HCa k le Hr) as Hka'.
      destruct Hfr as (_ & _ & HfC & _). by rewrite (fresh_cenv_key _ _ k HfC Hka) in Hka'.
    - (* an enclosing binder's entry is [R_f]'s *)
      assert (a0 = a) as ->.
      { apply (letloc_unique (DD := DD) (FD := FD) a0 t (SExp e) a lab0
          (MkTLabel RAfter (JExp (MkEJ Θf Gf Ωf (ELetLoc lf (LAfter tf) ef) τf Ωf'))) k le lf (LAfter tf) Hv);
          [by rewrite Hc|by rewrite Hc|exact Hsc|exact Hl0|exact He0|exact Hl|reflexivity|exact Hka]. }
      rewrite Hl in Hl0. injection Hl0 as <-. unfold letloc_entry in He0. simpl in He0. by injection He0 as -> ->.
  Qed.
End after.

(** ** lem:after-confined *)

(** lem:after-confined (Confinement of an after-bound location atom). Let
    [t] be a valid, clause-complete derivation of [Θ; G; Ω ⊢ e : τ ⊣ Ω'],
    [Ω]'s [A] of its sort at [Θ], [e] satisfying global binder uniqueness
    and scope discipline against [FD] and the bootstrap [L_b], [R_b]; let
    the node at [a] be T-LetLoc-After, binding [lf = L_f^{R.π}] at its own
    [Θ_f], its continuation premise [J_c] at [a ++ [0]]. Then, at every
    judgment of [J_c]'s subderivation (the addresses [a ++ [0] ++ r]):
    1. every pending location on [L_f] (input or output side) is seeded,
       and at [In(J_c)] they are exactly the seeded family;
    2. [R_f]'s [after] entry stands in [C], and it is the only entry keyed
       on [L_f];
    3. no T-DataConstructor or T-App records a location on [L_f]
       ([Records]) at a proper ancestor of [R.π]. *)
Theorem lem_after_confined DD FD t Θ G Ω e τ Ω' Lb Rb a Θf Gf Ωf lf tf ef τf Ωf' :
  TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') → AOfSort DD Θ (ac_A Ω) →
  SinglyBoundAgainst e FD Lb Rb →
  label_at t a = Some (MkTLabel RAfter (JExp (MkEJ Θf Gf Ωf (ELetLoc lf (LAfter tf) ef) τf Ωf'))) →
  ((∀ x, loc_atom x = loc_atom lf → (x ∈ BN t (MkBnd (a ++ [0]) SIn) ↔ Seeded DD Θf lf x)) ∧
   ∀ r sd x, loc_atom x = loc_atom lf → x ∈ BN t (MkBnd (a ++ [0] ++ r) sd) → Seeded DD Θf lf x) ∧
  (∀ r C, nodeC t (a ++ [0] ++ r) = Some C →
     C !! lf = Some (LAfter tf) ∧ ∀ k le, C !! k = Some le → loc_atom k = loc_atom lf → k = lf ∧ le = LAfter tf) ∧
  (∀ r lab x, label_at t (a ++ [0] ++ r) = Some lab → Records lab x → loc_atom x = loc_atom lf →
     ¬ ∃ π, π ≠ [] ∧ loc_pos lf = pos_extend (loc_pos x) π).
Proof.
  intros Hv Hcc Hc _ Hsb Hl.
  pose proof (SinglyBound_ScopeDisc_main _ _ _ _ Hsb) as Hsc.
  pose proof (after_confined_sub (DD := DD) (FD := FD) t Θ G Ω e τ Ω' a Θf Gf Ωf lf tf ef τf Ωf' Hv Hcc Hc Hsc Hl)
    as Hsub.
  refine (conj (conj (proj2 (proj2 (after_cont t a Θf Gf Ωf lf tf ef τf Ωf' Hv Hl))) Hsub) (conj _ _)).
  - intros r C HC. split.
    + assert (H0 : JC (tconcl t) = Some (tc_C G)) by (by rewrite Hc).
      apply (lem_cenv t (a ++ [0] ++ r) (tc_C G) C Hv H0 HC). right. exists a, r. eexists. split_and!; [done|exact Hl|done].
    + intros k le Hk Hka. exact (after_entry_only t Θ G Ω e τ Ω' a Θf Gf Ωf lf tf ef τf Ωf' _ C k le Hv Hc Hsc Hl HC Hk Hka).
  - (* item 3: what the rule records is pending there, so seeded, at [R.π] or below *)
    intros r lab x Hlr Hrec Hx (π & Hπ & Hpos).
    destruct (Hsub r SIn x Hx (Records_inN t _ lab x Hv Hlr Hrec)) as (πc & _ & ->).
    simpl in Hpos. destruct lf as [Lf [R0 π0]]. unfold pos_extend in Hpos. simpl in Hpos. injection Hpos as Hp.
    apply (f_equal length) in Hp. rewrite !length_app in Hp. destruct π; [done|]. simpl in Hp. lia.
Qed.
