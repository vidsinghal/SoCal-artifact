(** * lem:preservation-dc's root readings: the rooted constructor interface

    The Rocq counterpart of Lean's [dc_root_facts] ([Results/DCRoot.lean])
    and of the -dc proof's paragraph "Where [D_root] is read": the three
    results stated of a whole derivation and one of its T-DataConstructor
    nodes — lem:constructor-restores, cor:constructor-frontier-clear-post
    and lem:ancestor-clear — read at [D_root] and the actual node the
    rooted relation supplies, and carried to [D_step]'s own components.

    The contract is [PresHyps] (lem:preservation-lv's) at a [D_step]
    deriving [K(l, v⃗)], rooted in [D_root] through an explicit [D₀], a
    finite inert set [Q] and an address [p]: [Γ] arbitrary, [Q] possibly
    nonempty, no configuration. The step is the actual D-DataConstructor
    [BasicStep]. Nothing else is asked: the destination's resolution, root
    index and append are the step's own ([dc_step], at the unique
    resolution [chain_walk_dest] exhibits), the constructor's traversal
    over the appended store is chain-walk's (unique), and every hypothesis
    of the three results is derived.

    Five objects are kept apart:
    - [D_root], with its own input [Ω_r] and output [Ω_r'];
    - the occurrence: [D₀]'s own conclusion at [label_at D_root p], with
      [D₀]'s environments [Ω₀], [Ω₀'] ([Ω₀] agrees with [Ω_r], lem:descent);
    - [D₀] itself, the subtree at [p];
    - [D_step], the [Q]-restriction of [D₀]: the same rule data
      [RData τs Ls Ls'] ([RuleEq] at [RData] is equality, [rs_rule] leaves
      it), environments [Ω ≈ Ω₀ − Q], [Ω_o ≈ Ω₀' − Q];
    - the constructor's traversal over the appended store [S⁺].

    Exports.
    - [observe_root_loc]: a started family of an environment of its sort
      observes a location at [R.ε].
    - [DCRestores], [DCPostBound], [DCAncestorBound]: the three
      conclusions, as transparent predicates.
    - [dcr_occurrence]: the occurrence and the restriction, with: the
      destination's region outside [Q] (inert:absent at the located type);
      at every region outside [Q], [D_step]'s input and output observe as
      [D₀]'s; at every [R ∈ Q], [D₀]'s input and output hold [Unstarted]
      (observing [φ] at every path) while [D_step]'s hold no key (no
      observation at all) — an unstarted key and an undefined observation
      are different, and restored keys are never read at [D_step]'s
      outputs; and the root-region observation [A_r(R.ε)], derived from
      the rule's own [A] premise and [A_r]'s sort.
    - [dc_root_facts]: at the actual step: the resolution [⟨i⟩CF] (unique),
      [Θ' = Θ], [M' = M], [r' = l], [S' = S⁺], the fresh address, [S⁺] a
      write log; [f] (unique); (R1) [DCRestores] at [D_step]'s own
      [A_o, N_o, U_o]; (R2) [DCPostBound]; (R3) [DCAncestorBound] at
      [D_step]'s input [N, U], over the original store [S].
    - [cfg_dc_hyps]: at a configuration whose focus is a D-DataConstructor
      redex, the [Q = ∅] instance of the contract.

    Not assumed: [CfgWF], [Q = ∅], StoreWF at the root (derived by
    lem:inert-restore), the ancestor bounds, restoration, a setup record,
    the destination's resolution or traversal, a reduct package. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Store Results.Store Syntax Envs Results.Envs Resolve
  Results.Resolve Traversal Results.Traversal Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent
  Admission Results.Admission Dynamic Results.Dynamic Results.Adequacy StoreWF Results.StoreWF Alloc Results.Alloc
  Results.CfgClause Results.Descent Results.Inversion Results.StepReady Results.Restriction Results.InertRestore
  Results.Rooted Results.PreservationLV Results.ChainWalk Results.DCStep Results.ConstructorFrontierClear
  Results.CtorOutEntry Results.ConstructorRestores Results.AncestorClear.

(** ** Observations *)

Lemma observe_root_loc DD Θ A R π E :
  AOfSort DD Θ A → Observe DD Θ A R π (OLoc E) → ∃ E0, Observe DD Θ A R [] (OLoc E0).
Proof.
  intros Hs (τR & HΘ & _ & [(_ & [=])|(f & L & HR & _ & _)]).
  destruct (Hs R f HR) as (τR' & HΘ' & Hdom). rewrite HΘ in HΘ'. injection HΘ' as <-.
  destruct (proj2 (Hdom []) (PathOf_nil _ _)) as [L0 HL0].
  exists (MkLoc L0 (MkPos R [])), τR. split_and!; [done|constructor|]. right. by exists f, L0.
Qed.

Lemma Observe_lookup_eq DD Θ A1 A2 R π o : A1 !! R = A2 !! R → Observe DD Θ A1 R π o ↔ Observe DD Θ A2 R π o.
Proof. intros Heq. unfold Observe. by rewrite Heq. Qed.

(** Outside [Q], an environment equal to [A − Q] observes as [A]. *)
Lemma Observe_drop_out DD Θ Q A A' R π o :
  AEnvEq A' (a_drop Q A) → R ∉ Q → Observe DD Θ A' R π o ↔ Observe DD Θ A R π o.
Proof.
  intros HA HR. rewrite (Observe_proper A' (a_drop Q A) R π o HA). apply Observe_lookup_eq. by rewrite a_drop_out.
Qed.

(** At [Q], it has no key. *)
Lemma drop_in_none Q A A' R : AEnvEq A' (a_drop Q A) → R ∈ Q → A' !! R = None.
Proof. intros HA HR. specialize (HA R). rewrite a_drop_in in HA by done. by destruct (A' !! R). Qed.

Lemma dcr_no_key_obs DD Θ A R π o : A !! R = None → ¬ Observe DD Θ A R π o.
Proof. intros HN (τR & _ & _ & [(H & _)|(f & L & H & _)]); congruence. Qed.

Lemma Observe_unstarted DD Θ A R π : A !! R = Some Unstarted → PathsReg DD Θ R π → Observe DD Θ A R π OPhi.
Proof. intros HU (τR & HΘ & Hp). exists τR. split_and!; [done|done|]. left. by split. Qed.

(** ** The three conclusions *)

Section defs.
  Context (DD : Decls) (Θ : Theta) (St : Store) (M : MEnv) (l : Loc) (K : Con) (τ : Ty).

  Local Notation ρ := (loc_pos l).
  Local Notation L := (loc_atom l).
  Local Notation Sp i := (snoc St (MkAddr (loc_pos l) i) K).

  (** (R1) lem:constructor-restores' four items at every path of [τ], read
      at the output components [Ao], [No], [Uo] given. *)
  Definition DCRestores (i : nat) (CF : gmap Key cursor) (f : cursor) (Ao : AEnv) (No Uo : LocSet) : Prop :=
    ∀ π', PathOf DD τ π' → ∃ iπ τ', proj (CMk i CF) π' = Some iπ ∧ TypeAt DD τ π' τ' ∧ TyAt DD Θ (pos_extend ρ π') τ' ∧
      (* 1 *) ObsAt DD Θ Ao (pos_extend ρ π') (OLoc (MkLoc L (pos_extend ρ π'))) ∧
              MkLoc L (pos_extend ρ π') ∉ No ∧
      (* 2 *) MRes DD Θ M (MkLoc L (pos_extend ρ π')) iπ ∧
              ((∃ g, VWF DD (Sp i) (pos_extend ρ π') iπ τ' g) ∨ cur_idx iπ ∉ written_at (Sp i) (pos_extend ρ π')) ∧
              (∃ F, FPlus DD (Sp i) (pos_extend ρ π') iπ τ' F) ∧
              (π' = [] → iπ = CMk i CF ∧ τ' = τ ∧ ∀ F, FPlus DD (Sp i) ρ (CMk i CF) τ F → F = f) ∧
      (* 3 *) (π' ≠ [] → ∀ x, x ∈ No → loc_pos x ≠ pos_extend ρ π') ∧
      (* 4 *) (π' ≠ [] → ∀ Lu, MkLoc Lu (pos_extend ρ π') ∈ Uo →
         ∃ cu eu, MRes DD Θ M (MkLoc Lu (pos_extend ρ π')) cu ∧ VWF DD (Sp i) (pos_extend ρ π') cu τ' eu ∧
           (∀ e', VWF DD (Sp i) (pos_extend ρ π') cu τ' e' → e' = eu) ∧
           EndOf DD Θ St M (MkLoc Lu (pos_extend ρ π')) eu ∧
           ∀ πe, PathOf DD τ' πe → ∃ a b, root_at eu πe = Some a ∧ root_at iπ πe = Some b ∧ a ≤ b ∧
             ∀ F, FPlus DD (Sp i) (pos_extend ρ π') iπ τ' F → ∃ c, root_at F πe = Some c ∧ a ≤ c).

  (** (R2) cor:constructor-frontier-clear-post: [f]'s root above [i]; at
      every path of [τ], [f]'s projection defined and strictly above every
      written index of [S⁺] there. *)
  Definition DCPostBound (i : nat) (f : cursor) : Prop :=
    (∃ k, root_at f [] = Some k ∧ i < k) ∧
    ∀ π', PathOf DD τ π' → ∃ k, root_at f π' = Some k ∧
      (∀ n, n ∈ written_at (Sp i) (pos_extend ρ π') → n < k) ∧ (Z.of_nat k > max_idx (Sp i) (pos_extend ρ π'))%Z.

  (** (R3) lem:ancestor-clear, over [S], at the input [N], [U] given: at
      every proper prefix position and every member there at which [M] is
      defined, its resolution, a member boundary, and every member
      boundary's projection to the destination at or below [i]. *)
  Definition DCAncestorBound (N U : LocSet) (i : nat) : Prop :=
    ∀ ρq α Lx, pos_extend ρq α = ρ → α ≠ [] → MkLoc Lx ρq ∈ N ∪ U → MDef DD Θ M (MkLoc Lx ρq) →
      (∃ cx, MRes DD Θ M (MkLoc Lx ρq) cx) ∧ (∃ cb, MemBoundary DD Θ St M N U (MkLoc Lx ρq) cb) ∧
      ∀ cb, MemBoundary DD Θ St M N U (MkLoc Lx ρq) cb → ∃ cbα, proj cb α = Some cbα ∧ cur_idx cbα ≤ i.

  (** (R1) moves between output components that observe alike in the
      destination's family and have the same [N], [U]. *)
  Lemma DCRestores_transfer i CF f A1 N1 U1 A2 N2 U2 :
    DCRestores i CF f A1 N1 U1 →
    (∀ π' o, ObsAt DD Θ A1 (pos_extend ρ π') o → ObsAt DD Θ A2 (pos_extend ρ π') o) → N2 = N1 → U2 = U1 →
    DCRestores i CF f A2 N2 U2.
  Proof.
    intros HR Hobs -> -> π' Hπ'.
    destruct (HR π' Hπ') as (iπ & τ' & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11).
    exists iπ, τ'. split_and!; try done. by apply Hobs.
  Qed.
End defs.

(** ** The rooted node *)

Section dcr.
  Context {DD : Decls} {FD : list FunDecl} {b : Boot} {Θ : Theta} {St : Store} {M : MEnv} {Eout : Ctx}.
  Context {Dstep Droot D0 : rtree TLabel} {Q : gset Region} {p : NodeAddr}.
  Context {G : TyCtx} {Ω : AlCtx} {K : Con} {l : Loc} {vs : list Val} {τ̂ : LTy} {Ωo : AlCtx} {Ntgt Utgt : LocSet}.
  Context (H : PresHyps DD FD b Θ St M Eout Dstep Droot D0 Q p G Ω (EData K l vs) τ̂ Ωo Ntgt Utgt).

  Local Notation ρ := (loc_pos l).

  (** The occurrence of [D_step]'s rule in [D_root], and what the
      restriction changes. *)
  Theorem dcr_occurrence :
    ∃ Ωr er τr Ωr' Ω0 Ω0' τs Ls Ls',
      (* D_root *)
      tconcl Droot = JExp (MkEJ Θ G Ωr er τr Ωr') ∧ DischargedOutright (MkEJ Θ G Ωr er τr Ωr') ∧
      SinglyBoundAgainst er FD (b_atom b) (b_reg b) ∧ AOfSort DD Θ (ac_A Ωr) ∧
      StoreWF DD Θ (tc_S G) (tc_C G) (ac_A Ωr) (ac_N Ωr) (ac_U Ωr) M St ∧
      (* the occurrence: D₀'s own conclusion, a node of D_root at p *)
      LetPath Droot p ∧ subtree_at Droot p = Some D0 ∧ TValid DD FD D0 ∧ ClauseComplete D0 ∧
      label_at Droot p = Some (MkTLabel (RData τs Ls Ls') (JExp (MkEJ Θ G Ω0 (EData K l vs) τ̂ Ω0'))) ∧
      Rule_Data DD τs Ls Ls' (MkEJ Θ G Ω0 (EData K l vs) τ̂ Ω0') ∧ AlCtxEq Ω0 Ωr ∧
      (* D_step: the same rule data, D₀'s environments less Q's keys *)
      label_at Dstep [] = Some (MkTLabel (RData τs Ls Ls') (JExp (MkEJ Θ G Ω (EData K l vs) τ̂ Ωo))) ∧
      Rule_Data DD τs Ls Ls' (MkEJ Θ G Ω (EData K l vs) τ̂ Ωo) ∧
      AlCtxEq Ω (rs_al Q Ω0) ∧ AlCtxEq Ωo (rs_al Q Ω0') ∧
      ac_N Ω = ac_N Ωr ∧ ac_U Ω = ac_U Ωr ∧ ac_N Ωo = ac_N Ω0' ∧ ac_U Ωo = ac_U Ω0' ∧
      (* outside Q, D_step observes as D₀ *)
      pos_region ρ ∉ Q ∧
      (∀ R π o, R ∉ Q → (Observe DD Θ (ac_A Ω) R π o ↔ Observe DD Θ (ac_A Ω0) R π o) ∧
                        (Observe DD Θ (ac_A Ωo) R π o ↔ Observe DD Θ (ac_A Ω0') R π o)) ∧
      (* at Q: unstarted keys at D₀, no key at D_step *)
      (∀ R, R ∈ Q → ac_A Ω0 !! R = Some Unstarted ∧ ac_A Ω0' !! R = Some Unstarted ∧
         ac_A Ω !! R = None ∧ ac_A Ωo !! R = None ∧
         ∀ π, PathsReg DD Θ R π → Observe DD Θ (ac_A Ω0') R π OPhi ∧ ¬ ∃ o, Observe DD Θ (ac_A Ωo) R π o) ∧
      (* the root-region observation *)
      ∃ E0, Observe DD Θ (ac_A Ωr) (pos_region ρ) [] (OLoc E0).
  Proof.
    pose proof (ph_concl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hc.
    pose proof (ph_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hv.
    pose proof (ph_root_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as HvR.
    pose proof (ph_root_cc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as HccR.
    pose proof (ph_rooted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hrt.
    destruct (ph_root _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (Gr & Ωr0 & τr0 & Ωr0' & Hcr0 & Hsort).
    pose proof (ph_swf H) as Hswf.
    destruct (rooted_node b M Dstep Droot D0 Q p HvR HccR Hrt) as
      (Θ1 & G1 & Ωr & er & τr & Ωr' & Ω0 & e0 & τ0 & Ω0' & Ω1 & Ω1' & Hcr & Hdis & Hsb & Hp & Hs & Hv0 & Hcc0 & Hc0 &
       HΩ0 & _ & _ & _ & Hcs & HΩ & HΩ' & HQ & _ & HNe & HUe & Hrestore & _).
    rewrite Hc in Hcs. injection Hcs as <- <- <- <- <- <-.
    pose proof Hcr as Hcr1. rewrite Hcr0 in Hcr1. injection Hcr1 as HG1 HΩr1 _ _ _. subst Gr Ωr0.
    pose proof Hrt as (_ & _ & Hr & _).
    pose proof Hr as (_ & _ & HQi & _). rewrite Hc0 in HQi.
    (* D₀'s rule *)
    destruct (tinv_data (DD := DD) (FD := FD) D0 Θ G Ω0 K l vs τ̂ Ω0' Hv0 Hc0) as (τs & Ls & Ls' & ks & HD0 & HRd & _).
    assert (Hl0 : label_at D0 [] = Some (MkTLabel (RData τs Ls Ls') (JExp (MkEJ Θ G Ω0 (EData K l vs) τ̂ Ω0'))))
      by (unfold label_at; by rewrite HD0).
    (* D_step's rule: the same data *)
    destruct (tinv_data (DD := DD) (FD := FD) Dstep Θ G Ω K l vs τ̂ Ωo Hv Hc) as (τs1 & Ls1 & Ls1' & ks1 & HDs & HRds & _).
    destruct (restriction_node_exp Q M Dstep D0 [] _ _ _ _ _ _ _ Hr Hl0) as (r' & Ω2 & Ω2' & Hls & Hrr & _ & _ & _).
    assert (Hls' : label_at Dstep [] = Some (MkTLabel (RData τs1 Ls1 Ls1') (JExp (MkEJ Θ G Ω (EData K l vs) τ̂ Ωo))))
      by (unfold label_at; by rewrite HDs).
    rewrite Hls' in Hls. injection Hls as <- _ _. simpl in Hrr. injection Hrr as -> -> ->.
    (* the destination's region is not restricted *)
    assert (Hloc : lty_loc τ̂ = l).
    { clear - HRd. destruct G as [Γ Σ C], Ω0 as [A0 N0 U0], Ω0' as [A1 N1 U1]. eapply dc_loc. exact HRd. }
    assert (HRQ : pos_region ρ ∉ Q).
    { intros HRQ. destruct (HQi _ HRQ) as [(_ & _ & _ & Hne) _]. apply Hne. by rewrite Hloc. }
    pose proof HΩ as (HA & HN & HU). pose proof HΩ' as (HA' & HN' & HU').
    unfold rs_al in HA, HN, HU, HA', HN', HU'. cbn [ac_A ac_N ac_U] in HA, HN, HU, HA', HN', HU'.
    (* the root-region observation *)
    assert (HE0 : ∃ E0, Observe DD Θ (ac_A Ωr) (pos_region ρ) [] (OLoc E0)).
    { destruct (rule_data_inv _ _ _ _ _ _ _ _ _ _ _ HRd) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HAp & HA0 & _).
      assert (Hent : ∃ E, ObsAt DD Θ (ac_A Ω0) ρ (OLoc E)).
      { destruct (decide (length τs - num_factored τs (lty_ty τ̂) = 0)) as [Hp0|Hp0].
        - destruct (HA0 Hp0) as (a & _ & Ho & _). by eexists.
        - destruct (HAp ltac:(lia)) as (a & _ & Ho). by eexists. }
      destruct Hent as [E HE]. apply (observe_root_loc DD Θ _ _ (pos_path ρ) E Hsort).
      exact (Observe_proper_1 (ac_A Ω0) (ac_A Ωr) _ _ _ (proj1 HΩ0) HE). }
    exists Ωr, er, τr, Ωr', Ω0, Ω0', τs, Ls, Ls'.
    split_and!; try done.
    - exact (Hrestore St Hswf).
    - unfold label_at. by rewrite Hs, HD0.
    - intros R π o HR. split.
      + exact (Observe_drop_out DD Θ Q (ac_A Ω0) (ac_A Ω) R π o HA HR).
      + exact (Observe_drop_out DD Θ Q (ac_A Ω0') (ac_A Ωo) R π o HA' HR).
    - intros R HR. destruct (HQi R HR) as [HI _]. pose proof HI as ((HAu & _) & _).
      destruct (inert_step (DD := DD) (FD := FD) R D0 Hv0 Hcc0 ltac:(by rewrite Hc0)) as [Hout _].
      rewrite Hc0 in Hout. destruct Hout as (HAu' & _).
      pose proof (drop_in_none Q (ac_A Ω0') (ac_A Ωo) R HA' HR) as Hno.
      split_and!; [exact HAu|exact HAu'|exact (drop_in_none Q (ac_A Ω0) (ac_A Ω) R HA HR)|exact Hno|].
      intros π Hπ. split; [exact (Observe_unstarted DD Θ _ R π HAu' Hπ)|].
      intros (o & Ho). exact (dcr_no_key_obs DD Θ _ R π o Hno Ho).
  Qed.

  (** ** The interface at the actual step *)

  Theorem dc_root_facts Θ' S' M' r' :
    BasicStep DD FD Θ St M Eout (EData K l vs) Θ' S' M' r' →
    ∃ i CF f,
      (* the actual step: resolution, root index, append *)
      MRes DD Θ M l (CMk i CF) ∧ (∀ c, MRes DD Θ M l c → c = CMk i CF) ∧
      Θ' = Θ ∧ M' = M ∧ r' = EVal (VLoc l) ∧ S' = snoc St (MkAddr ρ i) K ∧
      MkAddr ρ i ∉ addrs St ∧ WLog (AllocPos DD Θ M) S' ∧ TagAt S' ρ i K ∧
      (* the constructor's traversal over the appended store *)
      TyAt DD Θ ρ (lty_ty τ̂) ∧ VWF DD S' ρ (CMk i CF) (lty_ty τ̂) f ∧
      (∀ f', VWF DD S' ρ (CMk i CF) (lty_ty τ̂) f' → f' = f) ∧
      (* (R1) restoration at D_step's own outputs *)
      DCRestores DD Θ St M l K (lty_ty τ̂) i CF f (ac_A Ωo) (ac_N Ωo) (ac_U Ωo) ∧
      (* (R2) the post-append bound *)
      DCPostBound DD St l K (lty_ty τ̂) i f ∧
      (* (R3) the ancestor member-boundary bound, over S, at D_step's input N, U *)
      DCAncestorBound DD Θ St M l (ac_N Ω) (ac_U Ω) i.
  Proof.
    intros Hst.
    pose proof (ph_wf H) as Hwf.
    pose proof (ph_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (Hlog & _).
    pose proof (ph_msort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as HM.
    pose proof (ph_root_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as HvR.
    pose proof (ph_root_cc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as HccR.
    destruct dcr_occurrence as (Ωr & er & τr & Ωr' & Ω0 & Ω0' & τs & Ls & Ls' & Hcr & Hdis & Hsb & Hsort & Hswfr & _ & _ & _ &
      _ & HJ & HRd & HΩ0 & _ & _ & _ & HΩ' & HNe & HUe & HNo & HUo & HRQ & Hobs & _ & E0 & HE0).
    pose proof HΩ0 as (HAJ & HNJ & HUJ).
    assert (Hout : ∀ y, y ∈ ac_U Ωr' → pos_path (loc_pos y) = []) by exact (proj2 Hdis).
    pose proof Hswfr as (_ & _ & _ & Hnur & _).
    (* the destination's unique resolution, and the step at it *)
    destruct (chain_walk_dest Droot Θ Ωr HvR St M HM Hnur p τs Ls Ls' Θ G Ω0 K l vs τ̂ Ω0' HJ HNJ)
      as (i & CF & Hcl & Hcuniq & _).
    destruct (dc_step Θ St M Eout K l vs Θ' S' M' r' i CF HM Hcl Hst) as (-> & -> & -> & ->).
    (* (R1) at D₀'s outputs *)
    destruct (constructor_restores_core Droot Θ G Ωr er τr Ωr' HvR HccR Hcr St M (b_atom b) (b_reg b) Hwf Hlog Hsort HM
      Hswfr Hsb Hout p τs Ls Ls' Θ G Ω0 K l vs τ̂ Ω0' HJ eq_refl HAJ HNJ HUJ E0 HE0 i CF Hcl) as (f & Hf & Hfu & HR1).
    assert (HTy : TyAt DD Θ ρ (lty_ty τ̂)) by (destruct (rule_data_inv _ _ _ _ _ _ _ _ _ _ _ HRd) as (_ & ? & _); done).
    (* (R2) *)
    destruct (cfc_post Droot Θ G Ωr er τr Ωr' HvR HccR Hcr St M (b_atom b) (b_reg b) Hwf Hlog Hsort HM Hswfr Hsb Hout
      p τs Ls Ls' Θ G Ω0 K l vs τ̂ Ω0' HJ eq_refl HAJ HNJ HUJ E0 HE0 i CF (lty_ty τ̂) f Hcl HTy Hf)
      as (Hfr & Hwl' & Htag & _ & _ & _ & Hroot & Hb).
    assert (HR1o : DCRestores DD Θ St M l K (lty_ty τ̂) i CF f (ac_A Ωo) (ac_N Ωo) (ac_U Ωo)).
    { (* (R1) carried to D_step's outputs: same N, U; same observations in R *)
      apply (DCRestores_transfer DD Θ St M l K (lty_ty τ̂) i CF f (ac_A Ω0') (ac_N Ω0') (ac_U Ω0')); [exact HR1| |done|done].
      intros π' o Ho. unfold ObsAt in *. rewrite (ac_region_extend ρ π') in Ho |- *.
      exact (proj2 (proj2 (Hobs _ _ _ HRQ)) Ho). }
    assert (HR2 : DCPostBound DD St l K (lty_ty τ̂) i f) by (split; [exact Hroot|exact Hb]).
    assert (HR3 : DCAncestorBound DD Θ St M l (ac_N Ω) (ac_U Ω) i).
    { (* (R3) at the root, whose N, U are D_step's *)
      intros ρq α Lx Hq Hne Hx Hdef. rewrite HNe, HUe in Hx |- *.
      destruct (ancestor_clear_core Droot Θ G Ωr er τr Ωr' HvR HccR Hcr St M (b_atom b) (b_reg b) Hwf Hlog Hsort HM Hswfr
        Hsb Hout p τs Ls Ls' Θ G Ω0 K l vs τ̂ Ω0' HJ eq_refl HAJ HNJ HUJ E0 HE0 (CMk i CF) ρq α Lx Hcl Hq Hne Hx Hdef)
        as (_ & Hres & Hex & Hall).
      split; [exact Hres|split; [exact Hex|exact Hall]]. }
    exists i, CF, f. do 14 (refine (conj _ _); [first [assumption|reflexivity]|]). exact HR3.
  Qed.
End dcr.

(** ** The configuration's [Q = ∅] instance *)

Theorem cfg_dc_hyps DD FD b Θ S M E K l vs τr t G Ω lr Ω' :
  CfgWFAt DD FD b Θ S M (fill E (EData K l vs)) τr t G Ω lr Ω' →
  ∃ Dstep Ω0 τ Ωc, subtree_at t (ctx_addr E) = Some Dstep ∧ AlCtxEq Ω0 Ω ∧
    PresHyps DD FD b Θ S M E Dstep t Dstep ∅ (ctx_addr E) G Ω0 (EData K l vs) τ Ωc (ac_N Ω') (ac_U Ω').
Proof.
  intros Hw.
  pose proof (CfgWFAt_clause_complete (DD := DD) (FD := FD) (b := b) (Θ := Θ) (S := S) (M := M)
    (e := fill E (EData K l vs)) (τ := τr) t G Ω lr Ω' Hw) as Hcc.
  pose proof Hw as (HG0 & Hv & Hc & Hdis & Hsb & Hgr & (Hlog & Hwf & Hswf & Hadq) & Hboot & (HMk & Hu & Hsort & _)).
  destruct (cfg_rooted (DD := DD) (FD := FD) b Θ S M _ τr t G Ω lr Ω' E (EData K l vs) Hw eq_refl) as (k & Hk & Hrt).
  destruct (descent_node (DD := DD) (FD := FD) E t Θ G Ω (EData K l vs) (MkLTy τr lr) Ω' Hv Hc)
    as (k' & Ω0 & τ & Ωc & Hk' & Hvk & Hck & HΩ & _).
  rewrite Hk in Hk'. injection Hk' as <-.
  exists k, Ω0, τ, Ωc. split_and!; [done|done|].
  pose proof HΩ as (HA & HN & HU).
  constructor.
  - exact Hck.
  - exact Hvk.
  - split_and!; [done|done| |].
    + rewrite HN, HU. eapply StoreWF_proper; [symmetry; exact HA|exact Hswf].
    + destruct Ω0 as [A0 N0 U0], Ω as [Ar Nr Ur]. simpl in HA, HN, HU. subst N0 U0.
      apply (Adequate_frame_proper G Ar A0 Nr Ur None (Some (EData K l vs)) S M FD (Some b)); [by symmetry|].
      by apply (Adequate_subject_fill (DD := DD) (FD := FD) (b := b) (Θ := Θ) (S := S) (M := M) G _ E).
  - destruct Hdis as [HdN HdU]. split; [|done]. simpl in HdN. by rewrite HN.
  - destruct Ω0 as [A0 N0 U0], Ω as [Ar Nr Ur]. simpl in HA, HN, HU. subst N0 U0.
    apply (Grounded_proper G A0 Ar Nr Ur M _ FD HA). exact Hgr.
  - intros z s Hz. rewrite HG0 in Hz. by rewrite lookup_empty in Hz.
  - by apply (SinglyBound_fill_sub E).
  - exact Hrt.
  - exact Hv.
  - exists G, Ω, (MkLTy τr lr), Ω'. split; [done|exact Hsort].
  - exact Hcc.
  - by split.
Qed.
