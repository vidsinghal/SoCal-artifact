(** * D-App's reduct package: examples

    Each example is labelled by what it is checked at:
    - full configuration: a [CfgWF] witness and an actual [BasicStep];
    - derivation-level: an actual valid, clause-complete derivation and an
      actual node of it, no configuration claimed;
    - store-level: concrete environments satisfying the section
      hypotheses of [Results.DAppPackage]'s [cone] lemmas, no derivation
      or configuration claimed.

    - [ex_cfg_package] (full configuration): [dapp_package_cfg] at
      [prog_f]'s initial configuration ([Examples.StoreWF.ex_cfgwf_f]) and
      its actual D-App step [Examples.DAppCfg.step_f] (the call
      [f [L_b^{R_b}] ()]). Stated concretely: the reduct [Leaf L_b^{R_b}],
      the output family [F] (holding [L_b^{R_b}] and [L_b^{R_b.(Node,1)}]),
      [𝒱 = ∅], the step data [dapp_sd (L_b^{R_b}) Tree []] (identity
      renaming, [Q_B = ∅], empty supply), the targets the configuration
      root's output pair, and the whole [ReductPackageAt] at the focused
      T-App node.
    - [ex_store_override] (store-level): [Examples.CallTransportStep]'s
      caller [Ahp] ([L1b] at [R_o.ε] and at [R_o.(MkBox,1).(Node,1)], [L_o]
      elsewhere), [L_out = L_o^{R_o.(MkBox,1)}] (a nonempty output prefix),
      [τ = Tree], [N₀ = {L_o^{R_o}, L_o^{R_o.(MkBox,1)}, L_o^{R_o.(MkBox,1).(Node,1)}}]
      ([Examples.CallDisjoint]'s [NB]), [F = {L_out, L_o^{R_o.(MkBox,1).(Node,1)}}],
      [B = A₁ = call_aenv(Ahp, L_out)], [A_o = Ahp]. At
      [q = R_o.(MkBox,1).(Node,1) ∈ 𝒞°] the caller observes [L1b] and the
      replacement [L_o]: the optional observations differ ([¬ ObsEq]), so
      [dapp_cone_clause]'s second disjunct is the one that holds there.
      [dapp_cone_inv] gives the three cone conditions at [N₀ ∖ F = {L_o^{R_o}}]
      ([L_out] and [L_o^{q}] are in [N₀] but not in [N₀ ∖ F]);
      [dapp_agree_pending] and [dapp_agree_roots] give agreement at
      [R_o.ε], where both observe [L1b] (kept outside the cone).
    - [ex_store_local] (store-level): on the same [Ahp] and [L_out], with
      the input [N₀ = {L_o^{R_o}}] (chosen; it is [Examples.CallDisjoint]'s
      T-App output set [Nm], not an actual call's input), the members of
      [N₀ ∪ F] not in [N₀] are exactly [F]'s two members (both absent from
      [N₀]) and are locally provided ([LocLocal]) at the call expression
      [h [L_o^{R_o.(MkBox,2)}; L_out] (L_o^{R_o.(MkBox,2)})] with no freshened
      names; [dapp_local_aenv] at the changed position [q]: region [R_o]
      and atom [L_o] are local there.
    - [ex_ctx_call] (derivation-level): [Examples.ClaimBelow]'s [tCz], the
      call [f [Lc3^ρ] ()], [ρ = R_o.(MkBox,1)], focused at address [[0]]
      under the nonempty context [let z = □ in …] ([fill E_z (f …) = eCz],
      [subtree_at tCz [0] = tCapp]). From that node's T-App premises
      (obtained by inverting its validity, not supplied): the D-App row
      [PendUp (PR_App Lc3^ρ Tree) tCapp (N₀ ∪ F)], [N₀ ∖ F = N_o] (T-App's
      own output), and the rp:aenv clauses at the node's components
      ([A₀ = A_o = AB0], [N₀ = NB0]): the cone clause, the three cone
      conditions at [N_o], agreement at [N_o]'s positions and at [R_o.ε],
      entry names, pending locality (the new member [Lc3^{ρ.(Node,1)}] is
      local at the call) and [dapp_local_aenv]'s observation clause. Here
      [AB0] already observes [Lc3] on the cone, so the override changes no
      observation; the changing override is [ex_store_override]'s.

    Limitations, and what is absent (not shown impossible):
    - The only configuration-level package is [ex_cfg_package], a call in
      the empty context ([E = □]), parameter-free, with an empty supply.
      No configuration-level example under a nonempty context is
      constructed, nor one where the override changes an observation or
      where [F] adds a pending member; this is not shown impossible (no
      [CfgWF] witness is built at such a call).
    - [ex_ctx_call] is not a configuration-level package: no store, map or
      [BasicStep] is involved and [dapp_package_cfg] is not applied; it
      exercises the section lemmas at an actual derivation node only.
    - [ex_store_override] and [ex_store_local] are store-level only. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Traversal Deriv Results.Deriv Typing Results.Typing
  Coherent Results.Coherent Results.AllocDomain Results.OutputAtoms Subst Results.Subst LocAction Results.LocAction
  Results.SubstLoc Rename Results.Rename Prepare Results.Prepare Admission Results.Admission Dynamic Results.Dynamic
  Results.SubstFresh CallSplit Results.CallSplit Results.CallCensus Relocate Results.Relocate Results.SigmaPar
  Results.SigmaCarry Results.PendingOut Results.FunBodyFresh Results.ResultRoot Results.StartBound Results.CallStage
  Traces Results.Traces Results.SimSubst Results.ArgStage Chains Results.Chains Flow Results.Flow Results.Weaken
  Results.Reconstruct Results.Census Results.DAppCensus StoreWF Results.StoreWF Results.InitCfg Results.Nursery
  Results.ClaimFlow Results.CEnv Results.CallDisjoint Results.DAppDisjoint Results.TraceMap Results.DAppCfg Effects
  Results.Effects Results.TransportDefs Results.Transport Results.PendingCensus Results.WritesIn Results.CallTransport
  Results.DAppTransport Results.ScopeTransport Results.ReductScope Results.ReductSingly Results.ReductAdequacy
  Results.Descent Results.DAppReduct Results.UnkeyedPending Package Results.DAppPackage
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.TypingMore Examples.Admission Examples.StoreWF
  Examples.DAppCfg Examples.ResultRoot Examples.CallDisjoint Examples.CallTransportStep
  Examples.Flow Examples.ClaimFlow Examples.ClaimDescends Examples.EntryFollows Examples.ClaimBelow.

(** ** The output family of a [Tree] output *)

Lemma outfam_Tree (l : Loc) :
  ∀ x, x ∈ ({[l; MkLoc (loc_atom l) (pos_extend (loc_pos l) [κN1])]} : LocSet) ↔ OutFam DD l Tree x.
Proof.
  intros x. unfold OutFam. rewrite elem_of_union, !elem_of_singleton. split.
  - intros [->| ->].
    + exists []. split; [constructor|]. rewrite pos_extend_nil. by destruct l.
    + exists [κN1]. split; [apply PathOf_Tree_N1|reflexivity].
  - intros (πc & Hp & ->). apply paths_Tree in Hp as [->| ->].
    + left. rewrite pos_extend_nil. by destruct l.
    + by right.
Qed.

(** ** 1. The package at a configuration (full configuration) *)

Theorem ex_cfg_package :
  ∃ t G Ω l Ω' ts0 xs0 ef0 ks Ω0 Ωc F A1 t5 B,
    CfgWFAt DD FDf bN Θf [] Mf main_f Tree t G Ω l Ω' ∧
    (* the focused T-App node, at the empty context's address *)
    subtree_at t (ctx_addr CHole) =
      Some (RNode (MkTLabel (RApp ts0 xs0 ef0) (JExp (MkEJ Θf G Ω0 main_f tT Ωc))) ks) ∧
    AlCtxEq Ω0 Ω ∧
    (* the output family *)
    (∀ x, x ∈ F ↔ OutFam DD (lr Lb) Tree x) ∧ lr Lb ∈ F ∧ lf ∈ F ∧
    call_aenv (DD := DD) Θf (ac_A Ω0) (lr Lb) = Some A1 ∧ AEnvEq B A1 ∧
    (* D_step discharged against the root's output pair *)
    Discharged (ac_N Ω0) (ac_N Ω') (ac_U Ω') ∧
    (* def:reduct-package: reduct [Leaf L_b^{R_b}], [𝒱 = ∅], D-App's step data *)
    ReductPackageAt DD FDf bN
      (RNode (MkTLabel (RApp ts0 xs0 ef0) (JExp (MkEJ Θf G Ω0 main_f tT Ωc))) ks)
      (MkEJ Θf G Ω0 main_f tT Ωc) (ac_N Ω') (ac_U Ω') [] Mf Θf [] Mf (EData Leaf (lr Lb) []) CHole CHole
      (dapp_sd (lr Lb) Tree [])
      (tc_S G) (tc_C G) A1 (ac_N Ω0 ∪ F) (ac_U Ω0) B ∅ t5.
Proof.
  destruct (dapp_package_cfg DD FDf bN Θf [] Mf CHole vf [lr Lb] [] Tree Θf [] Mf reduct_f ex_cfgwf_f step_f)
    as (_ & _ & _ & t & G & Ω & l & Ω' & ts0 & xs0 & ef0 & ks & Ω0 & t0 & Ωc & F & A1 & t5 & B & sup &
      Hw & Hs & HΩ0 & HF & HA1 & HB & _ & Hbr & _ & Hdis & _ & Hpkg).
  (* the call's output type *)
  assert (Ht0 : t0 = tT).
  { pose proof Hw as (_ & Hv & _). pose proof (TValid_subtree (DD := DD) (FD := FDf) _ _ _ Hv Hs) as Happ.
    destruct G, Ω0, Ωc. apply adequacy_App in Happ as (Hr & _). simpl in Hr.
    destruct Hr as (Hf0 & _ & _ & _ & _ & Hty & Hout & _). destruct (FunctionLookup_unique _ _ _ _ _ _ _ _ Hf0 FunctionLookup_f)
      as (-> & _ & _). simpl in Hout, Hty. injection Hout as Hout.
    by destruct t0; simpl in *; subst. }
  subst t0. rewrite reduct_f_eq in Hbr, Hpkg. simpl in Hbr. subst sup.
  exists t, G, Ω, l, Ω', ts0, xs0, ef0, ks, Ω0, Ωc, F, A1, t5, B. split_and!; try done.
  - apply HF. exists []. split; [constructor|reflexivity].
  - apply HF. exists [κN1]. split; [apply PathOf_Tree_N1|reflexivity].
Qed.

(** ** 2. A nonempty output prefix, an override that changes an observation (store-level) *)

(** [F] at [L_out = L_o^{R_o.(MkBox,1)}], [τ = Tree]. *)
Definition Fh : LocSet := {[lout; loutN]}.

Lemma Fh_spec x : x ∈ Fh ↔ OutFam DD lout Tree x.
Proof. exact (outfam_Tree lout x). Qed.

Lemma tyat_lout_h : TyAt DD Θh (loc_pos lout) Tree.
Proof. tyat. Qed.

Lemma obs_Ahp_lout : ObsAt DD Θh Ahp (loc_pos lout) (OLoc lout).
Proof. obs. Qed.

Lemma sole_NB : ∀ πc, PathOf DD Tree πc → πc ≠ [] → ∀ Lx, MkLoc Lx (pos_extend (loc_pos lout) πc) ∈ NB → Lx = loc_atom lout.
Proof.
  intros πc Hp Hne Lx HLx. apply paths_Tree in Hp as [->| ->]; [done|]. unfold NB in HLx. set_unfold in HLx.
  by repeat destruct HLx as [HLx|HLx]; simplify_eq.
Qed.

Lemma key_NB : ∀ x, x ∈ NB → is_Some (Ahp !! pos_region (loc_pos x)).
Proof. intros x Hx. unfold NB in Hx. set_unfold in Hx. repeat destruct Hx as [Hx|Hx]; subst; by eexists. Qed.

Lemma path_NB : ∀ x, x ∈ NB → PathsReg DD Θh (pos_region (loc_pos x)) (pos_path (loc_pos x)).
Proof.
  intros x Hx. unfold NB in Hx. set_unfold in Hx.
  repeat destruct Hx as [Hx|Hx]; subst; (exists Box; split; [reflexivity|apply paths_Box; tauto]).
Qed.

Lemma theta_Ahp : ∀ R, is_Some (Ahp !! R) → is_Some (Θh !! R).
Proof.
  intros R [s Hs]. unfold Ahp in Hs. apply lookup_singleton_Some in Hs as [<- _]. by eexists.
Qed.

Lemma NB_minus_Fh : NB ∖ Fh = {[lo0]}.
Proof.
  apply set_eq. intros x. rewrite elem_of_difference, elem_of_singleton. unfold NB, Fh. set_unfold. split.
  - intros [Hx Hn]. repeat destruct Hx as [Hx|Hx]; subst; [done|exfalso; tauto..].
  - intros ->. split; [tauto|]. intros [H|H]; simplify_eq.
Qed.

Theorem ex_store_override :
  ∃ A1, call_aenv (DD := DD) Θh Ahp lout = Some A1 ∧
    (* the caller and the replacement at [q = R_o.(MkBox,1).(Node,1)] *)
    ObsAt DD Θh Ahp (loc_pos loutN) (OLoc (MkLoc L1b (loc_pos loutN))) ∧
    ObsAt DD Θh A1 (loc_pos loutN) (OLoc loutN) ∧
    InConeProper DD Θh (loc_pos lout) (loc_pos loutN) ∧
    ¬ ObsEq DD Θh A1 Ahp (loc_pos loutN) ∧
    (* the cone clause, everywhere, and its second disjunct at [q] *)
    (∀ q, ObsEq DD Θh A1 Ahp q ∨ (InConeProper DD Θh (loc_pos lout) q ∧ ObsAt DD Θh A1 q (OLoc (MkLoc Lo q)))) ∧
    (InConeProper DD Θh (loc_pos lout) (loc_pos loutN) ∧ ObsAt DD Θh A1 (loc_pos loutN) (OLoc (MkLoc Lo (loc_pos loutN)))) ∧
    (* the three cone conditions at [N₀ ∖ F], relative to the caller *)
    ConeInv DD Θh lout Ahp Ahp (NB ∖ Fh) ∧
    lout ∈ NB ∧ loutN ∈ NB ∧ NB ∖ Fh = {[lo0]} ∧
    (* agreement at [N₀ ∖ F]'s positions and at the roots: [R_o.ε], where both observe [L1b] *)
    (∀ q, (∃ l, l ∈ NB ∖ Fh ∧ loc_pos l = q) → AgreeAt DD Θh A1 Ahp q) ∧
    (∀ R, is_Some (Ahp !! R) → AgreeAt DD Θh A1 Ahp (MkPos R [])) ∧
    ObsAt DD Θh A1 (MkPos Ro []) (OLoc l1b) ∧ ObsAt DD Θh Ahp (MkPos Ro []) (OLoc l1b).
Proof.
  destruct ex_h_prefix as (D3 & F & A1 & t' & B & _ & _ & _ & HA1 & _ & _ & _ & _ & _ & _ & _ & Ho0 & Ho1 & Hr1 & _).
  assert (HB : AEnvEq A1 A1) by reflexivity. assert (HAc : AEnvEq Ahp Ahp) by reflexivity.
  assert (Hcl := dapp_cone_clause Ahp Ahp A1 A1 NB Fh lout Tree HA1 HB HAc Fh_spec obs_Ahp_lout tyat_lout_h sole_NB).
  assert (Hcp : InConeProper DD Θh (loc_pos lout) (loc_pos loutN)).
  { split; [|by intros [=]]. apply InCone_desc. apply (desc_set_out DD Θh _ Tree _ tyat_lout_h).
    exists [κN1]. split; [apply PathOf_Tree_N1|reflexivity]. }
  assert (Hne : ¬ ObsEq DD Θh A1 Ahp (loc_pos loutN)).
  { intros Heq. apply obs_at_spec in Ho1. apply Heq, obs_at_spec in Ho1. rewrite Ho0 in Ho1. by injection Ho1. }
  assert (Hq : InConeProper DD Θh (loc_pos lout) (loc_pos loutN) ∧
                ObsAt DD Θh A1 (loc_pos loutN) (OLoc (MkLoc Lo (loc_pos loutN)))).
  { destruct (Hcl (loc_pos loutN)) as [H|H]; [by exfalso|exact H]. }
  assert (Hinv := dapp_cone_inv Ahp Ahp A1 NB Fh lout Tree HA1 HAc Fh_spec obs_Ahp_lout tyat_lout_h sole_NB).
  assert (Hag := dapp_agree_pending Ahp Ahp A1 A1 NB Fh lout Tree HA1 HB HAc Fh_spec obs_Ahp_lout tyat_lout_h sole_NB
      key_NB path_NB AOfSort_Ahp).
  assert (Hrt := dapp_agree_roots Ahp Ahp A1 A1 NB Fh lout Tree HA1 HB HAc Fh_spec obs_Ahp_lout tyat_lout_h sole_NB
      AOfSort_Ahp theta_Ahp).
  assert (H1 : lout ∈ NB) by (unfold NB; set_solver). assert (H2 : loutN ∈ NB) by (unfold NB; set_solver).
  assert (H3 : ObsAt DD Θh Ahp (MkPos Ro []) (OLoc l1b)) by obs.
  apply obs_at_spec in Ho0, Ho1, Hr1.
  exists A1. exact (conj HA1 (conj Ho0 (conj Ho1 (conj Hcp (conj Hne (conj Hcl (conj Hq (conj Hinv
    (conj H1 (conj H2 (conj NB_minus_Fh (conj Hag (conj Hrt (conj Hr1 H3)))))))))))))).
Qed.

(** ** 3. Locality of the added pending locations and of the override (store-level) *)

Theorem ex_store_local :
  ∃ A1, call_aenv (DD := DD) Θh Ahp lout = Some A1 ∧
    (* the new members of [N₀ ∪ F] against [N₀ = {L_o^{R_o}}]: [F]'s, local at the call *)
    (∀ x, x ∈ Nm ∪ Fh → x ∉ Nm → x ∈ Fh ∧ LocLocal main2 [] [] x) ∧
    lout ∉ Nm ∧ loutN ∉ Nm ∧
    (* allocation-entry locality: where the replacement observes another location *)
    (∀ q l1 l2, ObsAt DD Θh A1 q (OLoc l1) → ObsAt DD Θh Ahp q (OLoc l2) → l1 ≠ l2 →
       RegionLocal main2 [] (pos_region q) ∧ AtomLocal main2 [] (loc_atom l1)) ∧
    (* at the changed position [q = R_o.(MkBox,1).(Node,1)] *)
    RegionLocal main2 [] (pos_region (loc_pos loutN)) ∧ AtomLocal main2 [] (loc_atom loutN).
Proof.
  destruct ex_h_prefix as (D3 & F & A1 & t' & B & _ & _ & _ & HA1 & _ & _ & _ & _ & _ & _ & _ & Ho0 & Ho1 & _).
  assert (Hlo : lout ∈ [lp; lout]) by (right; left).
  destruct (call_out_names vh [lp; lout] [VLoc lp] lout Hlo) as [HLe HRe].
  destruct (dapp_local_aenv (DD := DD) (Θ := Θh) Ahp Ahp A1 A1 lout HA1 ltac:(reflexivity) ltac:(reflexivity)
    main2 [] [] HLe HRe) as (_ & L2 & _ & _).
  assert (Hloc : ∀ x, x ∈ Fh → LocLocal main2 [] [] x).
  { intros x Hx. apply Fh_spec in Hx as (πc & _ & ->). split; [left; exact HLe|left; exact HRe]. }
  assert (Hn1 : ∀ x, x ∈ Nm ∪ Fh → x ∉ Nm → x ∈ Fh ∧ LocLocal main2 [] [] x).
  { intros x Hx Hn. apply elem_of_union in Hx as [Hx|Hx]; [done|]. split; [done|by apply Hloc]. }
  assert (Hn2 : lout ∉ Nm) by (unfold Nm; set_unfold; by intros [=]).
  assert (Hn3 : loutN ∉ Nm) by (unfold Nm; set_unfold; by intros [=]).
  assert (Hq := L2 (loc_pos loutN) loutN (MkLoc L1b (loc_pos loutN))
    ltac:(by apply obs_at_spec) ltac:(by apply obs_at_spec) ltac:(by intros [=])).
  exists A1. exact (conj HA1 (conj Hn1 (conj Hn2 (conj Hn3 (conj L2 Hq))))).
Qed.

(** ** 4. A focused call under a nonempty context (derivation-level) *)

Notation lc3n := (MkLoc Lc3 (MkPos Ro [κB1; κN1])).

(** The context of [tCz]'s call: [let z = □ in …]. *)
Definition E_z : Ctx := CLet vzB (MkLTy Tree lc3) CHole eBw.

(** [F] at [L_out = Lc3^ρ], [τ = Tree]. *)
Definition Fz : LocSet := {[lc3; lc3n]}.

Lemma Fz_spec x : x ∈ Fz ↔ OutFam DD lc3 Tree x.
Proof. exact (outfam_Tree lc3 x). Qed.

Theorem ex_ctx_call :
  fill E_z eCapp = eCz ∧ ctx_addr E_z = [0] ∧ subtree_at tCz (ctx_addr E_z) = Some tCapp ∧
  TValid DD FDf tCz ∧ ClauseComplete tCz ∧
  (∀ x, x ∈ Fz ↔ OutFam DD lc3 Tree x) ∧
  (* rp:pending's D-App row at the focused node *)
  PendUp DD (PR_App lc3 Tree) tCapp (NB0 ∪ Fz) ∧
  (* T-App's own output pending set is [N₀ ∖ F] *)
  NB0 ∖ Fz = NBz ∧
  ∃ A1, call_aenv (DD := DD) Θh AB0 lc3 = Some A1 ∧
    (* the cone clause *)
    (∀ q, ObsEq DD Θh A1 AB0 q ∨ (InConeProper DD Θh (loc_pos lc3) q ∧ ObsAt DD Θh A1 q (OLoc (MkLoc Lc3 q)))) ∧
    (* the three cone conditions at T-App's output [N_o], relative to the call input *)
    ConeInv DD Θh lc3 AB0 AB0 NBz ∧
    (* agreement *)
    (∀ q, (∃ l, l ∈ NBz ∧ loc_pos l = q) → AgreeAt DD Θh A1 AB0 q) ∧
    (∀ R, is_Some (AB0 !! R) → AgreeAt DD Θh A1 AB0 (MkPos R [])) ∧
    (* entry names *)
    (∀ R f π a, A1 !! R = Some (Started f) → f π = Some a → AEnvOcc AB0 (NAtom a) ∨ a = Lc3) ∧
    (* pending locality: the new member [Lc3^{ρ.(Node,1)}] is local at the call *)
    (∀ x, x ∈ NB0 ∪ Fz → x ∉ NB0 → LocLocal eCapp [] [] x) ∧ lc3n ∈ NB0 ∪ Fz ∧ lc3n ∉ NB0 ∧
    (* allocation-entry locality *)
    (∀ q l1 l2, ObsAt DD Θh A1 q (OLoc l1) → ObsAt DD Θh AB0 q (OLoc l2) → l1 ≠ l2 →
       RegionLocal eCapp [] (pos_region q) ∧ AtomLocal eCapp [] (loc_atom l1)).
Proof.
  (* T-App's premises at the node, by inversion of its validity *)
  pose proof valid_tCapp as Hv. unfold tCapp, leaf in Hv. apply adequacy_App in Hv as (Hr & _).
  unfold ΩB0, ΩBz, eCapp in Hr. simpl in Hr.
  destruct Hr as (_ & _ & _ & _ & _ & _ & _ & HT & _ & _ & Hobs & Hoth & _ & HNout & _).
  assert (Hsole : ∀ πc, PathOf DD Tree πc → πc ≠ [] → ∀ Lx, MkLoc Lx (pos_extend (loc_pos lc3) πc) ∈ NB0 →
            Lx = loc_atom lc3).
  { intros πc Hp Hne Lx HLx. exact (proj2 (proj2 (Hoth πc Hp Hne)) Lx HLx). }
  assert (Hkey : ∀ x, x ∈ NB0 → is_Some (AB0 !! pos_region (loc_pos x))).
  { intros x Hx. unfold NB0 in Hx. set_unfold in Hx. repeat destruct Hx as [Hx|Hx]; subst; by eexists. }
  assert (Hpath : ∀ x, x ∈ NB0 → PathsReg DD Θh (pos_region (loc_pos x)) (pos_path (loc_pos x))).
  { intros x Hx. unfold NB0 in Hx. set_unfold in Hx.
    repeat destruct Hx as [Hx|Hx]; subst; (exists Box; split; [reflexivity|apply paths_Box; tauto]). }
  assert (HΘ : ∀ R, is_Some (AB0 !! R) → is_Some (Θh !! R)).
  { intros R [s Hs]. unfold AB0 in Hs. apply lookup_singleton_Some in Hs as [<- _]. by eexists. }
  assert (HNo : NB0 ∖ Fz = NBz).
  { apply set_eq. intros x. rewrite elem_of_difference, Fz_spec, HNout. done. }
  destruct (call_aenv_defined (DD := DD) Θh AB0 lc3 (proj2 (obs_at_spec _ _ _ _ _) Hobs)) as [A1 HA1].
  assert (HB : AEnvEq A1 A1) by reflexivity. assert (HAc : AEnvEq AB0 AB0) by reflexivity.
  assert (Hlo : lc3 ∈ [lc3]) by left.
  destruct (call_out_names vf [lc3] [] lc3 Hlo) as [HLe HRe].
  split_and!.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact valid_tCz.
  - exact cc_tCz.
  - exact Fz_spec.
  - eexists. split; [reflexivity|]. simpl. intros x. rewrite elem_of_union, Fz_spec. done.
  - exact HNo.
  - exists A1. split_and!.
    + exact HA1.
    + exact (dapp_cone_clause AB0 AB0 A1 A1 NB0 Fz lc3 Tree HA1 HB HAc Fz_spec Hobs HT Hsole).
    + rewrite <-HNo. exact (dapp_cone_inv AB0 AB0 A1 NB0 Fz lc3 Tree HA1 HAc Fz_spec Hobs HT Hsole).
    + rewrite <-HNo. exact (dapp_agree_pending AB0 AB0 A1 A1 NB0 Fz lc3 Tree HA1 HB HAc Fz_spec Hobs HT Hsole
        Hkey Hpath AOfSort_AB0).
    + exact (dapp_agree_roots AB0 AB0 A1 A1 NB0 Fz lc3 Tree HA1 HB HAc Fz_spec Hobs HT Hsole AOfSort_AB0 HΘ).
    + exact (dapp_entry_names AB0 A1 A1 lc3 HA1 HB).
    + intros x Hx Hn. apply elem_of_union in Hx as [Hx|Hx]; [done|]. apply Fz_spec in Hx as (πc & _ & ->).
      split; [left; exact HLe|left; exact HRe].
    + apply elem_of_union. right. unfold Fz. set_solver.
    + unfold NB0. set_unfold. intros Hx. repeat destruct Hx as [Hx|Hx]; simplify_eq.
    + destruct (dapp_local_aenv (DD := DD) (Θ := Θh) AB0 AB0 A1 A1 lc3 HA1 HB HAc eCapp [] [] HLe HRe)
        as (_ & L2 & _ & _). exact L2.
Qed.
