(** * D-App's reduct package at a configuration

    The remaining items of def:reduct-package at D-App, and the package
    assembled at a configuration call ([dapp_package_cfg]).

    The store-level part (section [cone]) reads the replacement
    [A₁ = call_aenv(A, L_out)], the transported output [B ≈ A₁], the call's
    own input [A], T-App's own output [A_o ≈ A] and pending output
    [N_o = N ∖ F]:
    - agreement (both observations defined, the same) at every position
      [N_o] holds a location ([dapp_agree_pending]) and at every [R.ε]
      with [R] a key of [A] ([dapp_agree_roots]); definedness at the
      first comes from cor:unkeyed-not-settled at the configuration root
      ([cfg_pending_keyed]);
    - entry names: every raw family entry of [B] is an atom of [A]'s or
      [L_out]'s ([dapp_entry_names]);
    - the cone clause: [B] observes as [A_o] (both possibly undefined)
      everywhere but the proper cone [𝒞°], where it observes [L_out^q]
      ([dapp_cone_clause]); the output position [ρ_out] itself is not in
      [𝒞°], and there the two agree;
    - the three cone conditions at [A_o], [N_o], relative to [A]
      ([dapp_cone_inv]);
    - allocation-entry locality, both kinds, for [A₁] against [A] and [B]
      against [A_o] ([dapp_local_aenv]).

    [dapp_package_cfg] assembles def:reduct-package for the focused call
    node [D_step] (the T-App node descent selects), with the identity
    renaming, [Q_B = ∅] and [𝒱 = ∅], at [dapp_reduct_facts]'s witness, step and
    transported tree [t₅]. Its targets are the enclosing derivation's (the
    configuration root's outputs), against which [D_step] is discharged and
    which hold no location on [L_out]'s atom (both derived). The context of
    the step is the empty one ([D_B = D_step]); containment is read against
    the whole expression [E[r']]. This is the package of the specialization
    [D_root] = the configuration witness, [Q = ∅]; the surrounding let
    derivation is not rebuilt. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent
  Results.AllocDomain Results.OutputAtoms Subst Results.Subst LocAction Results.LocAction Results.SubstLoc Rename
  Results.Rename Prepare Results.Prepare Admission Results.Admission Dynamic Results.Dynamic Results.SubstFresh
  CallSplit Results.CallSplit Results.CallCensus Relocate Results.Relocate Results.SigmaPar Results.SigmaCarry
  Results.PendingOut Results.FunBodyFresh Results.ResultRoot Results.StartBound Results.CallStage Traces
  Results.SimSubst Results.ArgStage KeyImage Results.KeyImage Chains Results.Chains Flow Results.Flow Results.Weaken
  Results.Reconstruct Results.Census Results.DAppCensus StoreWF Results.Adequacy Results.Descent Results.Inversion
  Results.CfgClause Results.InitPrereq Results.Nursery Results.ClaimFlow Results.CEnv Results.CallDisjoint
  Results.DAppDisjoint Results.TraceMap Results.TraceChain
  Results.CrealWF Results.Adequacy Results.DAppCensus Results.DAppDisjoint Results.Descent Results.TraceMap
  Results.TraceDom Results.TraceChain Results.DAppCfg Results.TransportDefs Results.Transport Results.PendingCensus
  Results.WritesIn Results.CallTransport Effects Results.Effects Results.StoreWF Alloc Resolve Results.Resolve
  Results.DAppTransport Results.FreshenInv Results.ScopeTransport Results.ReductScope Results.ReductSingly Results.StepReady
  Results.ReductAdequacy Results.RootAtom Results.ApSetup Results.ApInvariant Results.DAppInvariant
  Results.DAppReduct Results.UnkeyedPending Package.

(** ** D-App's step data *)

(** The identity renaming, no region allocated, [L_out] the call output, no
    key bound, the supply's names freshened, no write, the D-App row. *)
Definition dapp_sd (lout : Loc) (τ : Ty) (sup : list Name) : StepData :=
  MkSD ren_id [] (Some lout) None (atoms_of sup) (regions_of sup) None (PR_App lout τ).

(** ** Observations *)

Lemma obs_eq_of DD Θ A1 A2 q : obs_at DD Θ A1 q = obs_at DD Θ A2 q → ObsEq DD Θ A1 A2 q.
Proof. intros H o. rewrite <-!obs_at_spec. by rewrite H. Qed.

Lemma obs_at_proper DD Θ A A' q : AEnvEq A A' → obs_at DD Θ A q = obs_at DD Θ A' q.
Proof.
  intros H. destruct (obs_at DD Θ A q) as [o|] eqn:E1; destruct (obs_at DD Θ A' q) as [o'|] eqn:E2; try done.
  - apply obs_at_spec in E1, E2. unfold ObsAt in *. f_equal. eapply Observe_functional; [|exact E2].
    by apply (Observe_proper_1 _ _ _ _ _ H).
  - apply obs_at_spec in E1. unfold ObsAt in E1. apply (Observe_proper_1 _ _ _ _ _ H) in E1.
    apply obs_at_spec in E1. by rewrite E1 in E2.
  - apply obs_at_spec in E2. unfold ObsAt in E2. apply (Observe_proper_1 _ _ _ _ _ (symmetry H)) in E2.
    apply obs_at_spec in E2. by rewrite E2 in E1.
Qed.

Lemma InCone_desc DD Θ ρ q : InCone DD Θ ρ q ↔ desc_set DD Θ ρ q = true.
Proof. unfold InCone, desc_set. by rewrite bool_decide_eq_true. Qed.

Lemma obs_defined DD Θ A R π : AOfSort DD Θ A → is_Some (A !! R) → PathsReg DD Θ R π → ∃ o, Observe DD Θ A R π o.
Proof.
  intros Hs [s Hk] (τR & HR & Hp). destruct s as [|f].
  - exists OPhi, τR. split_and!; [done|done|]. left. by split.
  - destruct (Hs R f Hk) as (τR' & HR' & Hf). rewrite HR in HR'. injection HR' as <-.
    destruct (proj2 (Hf π) Hp) as [L HL]. exists (OLoc (MkLoc L (MkPos R π))), τR. split_and!; [done|done|].
    right. by exists f, L.
Qed.

Section cone.
  Context {DD : Decls} {Θ : Theta}.
  Context (A0 Ac A1 B : AEnv) (N0 F : LocSet) (lout : Loc) (τ : Ty).
  Context (HA1 : call_aenv (DD := DD) Θ A0 lout = Some A1) (HB : AEnvEq B A1) (HAc : AEnvEq Ac A0).
  Context (HF : ∀ x, x ∈ F ↔ OutFam DD lout τ x).
  Context (Hobs : ObsAt DD Θ A0 (loc_pos lout) (OLoc lout)) (HT : TyAt DD Θ (loc_pos lout) τ).
  Context (Hsole : ∀ πc, PathOf DD τ πc → πc ≠ [] → ∀ Lx, MkLoc Lx (pos_extend (loc_pos lout) πc) ∈ N0 → Lx = loc_atom lout).
  Context (Hkey : ∀ x, x ∈ N0 → is_Some (A0 !! pos_region (loc_pos x))).
  Context (Hpath : ∀ x, x ∈ N0 → PathsReg DD Θ (pos_region (loc_pos x)) (pos_path (loc_pos x))).
  Context (Hsort : AOfSort DD Θ A0) (HΘ : ∀ R, is_Some (A0 !! R) → is_Some (Θ !! R)).

  Notation ρ := (loc_pos lout).
  Notation L := (loc_atom lout).

  Lemma dapp_B_in q : InCone DD Θ ρ q → obs_at DD Θ B q = Some (OLoc (MkLoc L q)).
  Proof. intros Hq. rewrite (obs_at_proper _ _ _ _ _ HB). apply (call_aenv_in Θ A0 lout A1 q HA1). by apply InCone_desc. Qed.

  Lemma dapp_B_out q : ¬ InCone DD Θ ρ q → obs_at DD Θ B q = obs_at DD Θ A0 q.
  Proof.
    intros Hq. rewrite (obs_at_proper _ _ _ _ _ HB). apply (call_aenv_out Θ A0 lout A1 q HA1).
    destruct (desc_set DD Θ ρ q) eqn:E; [|done]. exfalso. by apply Hq, InCone_desc.
  Qed.

  Lemma dapp_Ac_obs q : obs_at DD Θ Ac q = obs_at DD Θ A0 q.
  Proof. by apply obs_at_proper. Qed.

  Lemma dapp_A0_at_out : obs_at DD Θ A0 ρ = Some (OLoc lout).
  Proof. by apply obs_at_spec. Qed.

  Lemma dapp_lout_in_cone : InCone DD Θ ρ ρ.
  Proof.
    destruct HT as (τR & HR & Ht). split; [done|]. exists τR. split; [done|]. exists τ, []. split_and!; [done|constructor|].
    by rewrite app_nil_r.
  Qed.

  Lemma dapp_lout_eta' : MkLoc L ρ = lout.
  Proof. by destruct lout. Qed.

  (** A position of the proper cone is [ρ_out.π_c], [π_c ≠ ε] a path of [τ]. *)
  Lemma dapp_cone_proper_inv q : InConeProper DD Θ ρ q → ∃ πc, PathOf DD τ πc ∧ πc ≠ [] ∧ q = pos_extend ρ πc.
  Proof.
    intros [[Hr (τR & HR & (τ' & πc & Ht' & Hp & Hq))] Hne]. destruct HT as (τR' & HR' & Ht).
    rewrite HR in HR'. injection HR' as <-. rewrite (TypeAt_functional _ _ _ _ Ht' Ht) in Hp.
    exists πc. split_and!; [done| |].
    - intros ->. apply Hne. destruct q as [Rq πq]. simpl in *. rewrite app_nil_r in Hq. destruct lout as [? []]. simpl in *. by subst.
    - destruct q as [Rq πq]. unfold pos_extend. simpl in *. by subst.
  Qed.

  (** Members of [N ∖ F] stand outside the proper cone. *)
  Lemma dapp_No_off_cone x : x ∈ N0 ∖ F → ¬ InConeProper DD Θ ρ (loc_pos x).
  Proof.
    intros [HxN HxF]%elem_of_difference Hc. destruct (dapp_cone_proper_inv _ Hc) as (πc & Hp & Hne & Hq).
    destruct x as [Lx qx]. simpl in Hq. subst qx. pose proof (Hsole πc Hp Hne Lx HxN) as ->.
    apply HxF, HF. by exists πc.
  Qed.

  Lemma dapp_lout_in_F : lout ∈ F.
  Proof. apply HF. exists []. split; [constructor|]. rewrite pos_extend_nil. by destruct lout. Qed.

  (** ** Agreement *)

  Theorem dapp_agree_pending q : (∃ l, l ∈ N0 ∖ F ∧ loc_pos l = q) → AgreeAt DD Θ B Ac q.
  Proof.
    intros (x & Hx & <-). pose proof (dapp_No_off_cone x Hx) as Hoff. apply elem_of_difference in Hx as [HxN _].
    unfold AgreeAt. destruct (decide (InCone DD Θ ρ (loc_pos x))) as [Hc|Hc].
    - assert (Hxq : loc_pos x = ρ) by (destruct (decide (loc_pos x = ρ)) as [?|Hn]; [done|exfalso; by apply Hoff]).
      exists (OLoc lout). change (ObsAt DD Θ B (loc_pos x) (OLoc lout) ∧ ObsAt DD Θ Ac (loc_pos x) (OLoc lout)).
      rewrite <-!obs_at_spec, dapp_Ac_obs, Hxq, dapp_A0_at_out. split; [|done]. rewrite dapp_B_in by apply dapp_lout_in_cone. by rewrite dapp_lout_eta'.
    - destruct (obs_defined DD Θ A0 _ _ Hsort (Hkey x HxN) (Hpath x HxN)) as [o Ho]. exists o.
      change (ObsAt DD Θ B (loc_pos x) o ∧ ObsAt DD Θ Ac (loc_pos x) o).
      rewrite <-!obs_at_spec, dapp_Ac_obs, dapp_B_out by done. split; by apply obs_at_spec.
  Qed.

  Theorem dapp_agree_roots R : is_Some (A0 !! R) → AgreeAt DD Θ B Ac (MkPos R []).
  Proof.
    intros Hk. unfold AgreeAt. simpl. destruct (decide (InCone DD Θ ρ (MkPos R []))) as [Hc|Hc].
    - assert (Hq : MkPos R [] = ρ).
      { destruct Hc as [Hr (τR & _ & (τ' & πc & _ & _ & Hq))]. simpl in *. symmetry in Hq.
        apply app_eq_nil in Hq as [Hq ->]. destruct lout as [? []]. simpl in *. by subst. }
      exists (OLoc lout). change (ObsAt DD Θ B (MkPos R []) (OLoc lout) ∧ ObsAt DD Θ Ac (MkPos R []) (OLoc lout)).
      rewrite <-!obs_at_spec, dapp_Ac_obs, Hq, dapp_A0_at_out. split; [|done]. rewrite dapp_B_in by apply dapp_lout_in_cone. by rewrite dapp_lout_eta'.
    - destruct (HΘ R Hk) as [τR HR]. destruct (obs_defined DD Θ A0 R [] Hsort Hk ltac:(exists τR; split; [done|constructor]))
        as [o Ho]. exists o.
      change (ObsAt DD Θ B (MkPos R []) o ∧ ObsAt DD Θ Ac (MkPos R []) o).
      rewrite <-!obs_at_spec, dapp_Ac_obs, dapp_B_out by done. split; by apply obs_at_spec.
  Qed.

  (** ** Entry names: [B]'s raw family entries *)

  Theorem dapp_entry_names R f π a : B !! R = Some (Started f) → f π = Some a → AEnvOcc A0 (NAtom a) ∨ a = L.
  Proof.
    intros HR Hf. assert (Ho : AEnvOcc B (NAtom a)) by (exists R, (Started f); split; [done|right; by exists π, a]).
    apply (AEnvOcc_proper _ _ _ HB) in Ho. destruct (call_aenv_occ DD Θ A0 lout A1 _ HA1 Ho) as [H|H]; [by left|].
    right. by injection H.
  Qed.

  (** ** The cone clause *)

  Theorem dapp_cone_clause q :
    ObsEq DD Θ B Ac q ∨ (InConeProper DD Θ ρ q ∧ ObsAt DD Θ B q (OLoc (MkLoc L q))).
  Proof.
    destruct (decide (InCone DD Θ ρ q)) as [Hc|Hc].
    - destruct (decide (q = ρ)) as [->|Hne].
      + left. apply obs_eq_of. rewrite dapp_Ac_obs, dapp_A0_at_out, dapp_B_in by apply dapp_lout_in_cone. by rewrite dapp_lout_eta'.
      + right. split; [by split|]. apply obs_at_spec. by apply dapp_B_in.
    - left. apply obs_eq_of. by rewrite dapp_Ac_obs, dapp_B_out.
  Qed.

  (** ** The three cone conditions, at [A_o], [N_o], relative to [A] *)

  Theorem dapp_cone_inv : ConeInv DD Θ lout A0 Ac (N0 ∖ F).
  Proof.
    split_and!.
    - intros x Hx. by apply dapp_No_off_cone.
    - intros [_ Hn]%elem_of_difference. by apply Hn, dapp_lout_in_F.
    - intros q _. apply obs_eq_of. by apply dapp_Ac_obs.
  Qed.

  (** ** Allocation-entry locality *)

  Lemma dapp_keys_A1 R : is_Some (A1 !! R) ↔ is_Some (A0 !! R).
  Proof. by apply (call_aenv_keys Θ A0 lout A1 R HA1). Qed.

  Lemma dapp_keys_B R : is_Some (B !! R) ↔ is_Some (A0 !! R).
  Proof.
    rewrite <-dapp_keys_A1. pose proof (HB R) as H. destruct (B !! R), (A1 !! R); simpl in H; try done;
      split; intros [? ?]; by try eexists.
  Qed.

  Lemma dapp_keys_Ac R : is_Some (Ac !! R) ↔ is_Some (A0 !! R).
  Proof.
    pose proof (HAc R) as H. destruct (Ac !! R), (A0 !! R); simpl in H; try done; split; intros [? ?]; by try eexists.
  Qed.

  (** Where the replacement and the original observe different locations,
      the position is in the cone and the replacement observes [L_out]'s
      atom there. *)
  Lemma dapp_diff_in_cone (Arep Aorig : AEnv) q l1 l2 :
    (∀ q, InCone DD Θ ρ q → obs_at DD Θ Arep q = Some (OLoc (MkLoc L q))) →
    (∀ q, ¬ InCone DD Θ ρ q → obs_at DD Θ Arep q = obs_at DD Θ Aorig q) →
    ObsAt DD Θ Arep q (OLoc l1) → ObsAt DD Θ Aorig q (OLoc l2) → l1 ≠ l2 →
    InCone DD Θ ρ q ∧ loc_atom l1 = L.
  Proof.
    intros Hin Hout H1 H2 Hne. apply obs_at_spec in H1, H2. destruct (decide (InCone DD Θ ρ q)) as [Hc|Hc].
    - split; [done|]. rewrite (Hin q Hc) in H1. by injection H1 as <-.
    - exfalso. rewrite (Hout q Hc), H2 in H1. injection H1 as ->. done.
  Qed.

  Theorem dapp_local_aenv (e : Expr) (fa : list Atom) (fr : list Region) :
    NAtom L ∈ expr_names e → NRegion (pos_region ρ) ∈ expr_names e →
    (∀ R s, A1 !! R = Some s → A0 !! R = None →
       RegionLocal e fr R ∧ ∀ f π a, s = Started f → f π = Some a → AtomLocal e fa a) ∧
    (∀ q l1 l2, ObsAt DD Θ A1 q (OLoc l1) → ObsAt DD Θ A0 q (OLoc l2) → l1 ≠ l2 →
       RegionLocal e fr (pos_region q) ∧ AtomLocal e fa (loc_atom l1)) ∧
    (∀ q l1 l2, ObsAt DD Θ B q (OLoc l1) → ObsAt DD Θ Ac q (OLoc l2) → l1 ≠ l2 →
       RegionLocal e fr (pos_region q) ∧ AtomLocal e fa (loc_atom l1)) ∧
    (∀ R s, B !! R = Some s → Ac !! R = None →
       RegionLocal e fr R ∧ ∀ f π a, s = Started f → f π = Some a → AtomLocal e fa a).
  Proof.
    intros HLe HRe. split_and!.
    - intros R s Hs Hn. exfalso. destruct (proj1 (dapp_keys_A1 R) (ex_intro _ s Hs)) as [? ?]. congruence.
    - intros q l1 l2 H1 H2 Hne.
      destruct (dapp_diff_in_cone A1 A0 q l1 l2 (λ q Hq, call_aenv_in Θ A0 lout A1 q HA1 (proj1 (InCone_desc _ _ _ _) Hq))
        (λ q Hq, call_aenv_out Θ A0 lout A1 q HA1 ltac:(destruct (desc_set DD Θ ρ q) eqn:E; [exfalso; by apply Hq, InCone_desc|done]))
        H1 H2 Hne) as [[Hr _] Ha].
      split; [left; by rewrite Hr|left; by rewrite Ha].
    - intros q l1 l2 H1 H2 Hne.
      destruct (dapp_diff_in_cone B Ac q l1 l2 dapp_B_in (λ q Hq, eq_trans (dapp_B_out q Hq) (eq_sym (dapp_Ac_obs q))) H1 H2 Hne)
        as [[Hr _] Ha].
      split; [left; by rewrite Hr|left; by rewrite Ha].
    - intros R s Hs Hn. exfalso. destruct (proj1 (dapp_keys_B R) (ex_intro _ s Hs)) as [s' Hs'].
      destruct (proj2 (dapp_keys_Ac R) (ex_intro _ s' Hs')) as [? ?]. congruence.
  Qed.
End cone.

(** ** The package at a configuration call *)

Lemma call_out_names fn locs vs lout : lout ∈ locs →
  NAtom (loc_atom lout) ∈ expr_names (EApp fn locs vs) ∧ NRegion (pos_region (loc_pos lout)) ∈ expr_names (EApp fn locs vs).
Proof.
  intros Hl. cbn [expr_names]. split; right; apply elem_of_app; left; apply elem_of_list_join;
    exists (loc_names lout); (split; [unfold loc_names, pos_names; set_solver|by apply elem_of_list_fmap_1]).
Qed.

Theorem dapp_package_cfg DD FD b Θ S M E fn locs vs τr Θ' S' M' r' :
  CfgWF DD FD b Θ S M (fill E (EApp fn locs vs)) τr →
  BasicStep DD FD Θ S M E (EApp fn locs vs) Θ' S' M' r' →
  Θ' = Θ ∧ S' = S ∧ M' = M ∧
  ∃ t G Ω l Ω' ts0 xs0 ef0 ks Ω0 t0 Ωc F A1 t5 B sup,
    CfgWFAt DD FD b Θ S M (fill E (EApp fn locs vs)) τr t G Ω l Ω' ∧
    subtree_at t (ctx_addr E) =
      Some (RNode (MkTLabel (RApp ts0 xs0 ef0) (JExp (MkEJ Θ G Ω0 (EApp fn locs vs) t0 Ωc))) ks) ∧
    AlCtxEq Ω0 Ω ∧
    (∀ x, x ∈ F ↔ OutFam DD (lty_loc t0) (lty_ty t0) x) ∧
    call_aenv (DD := DD) Θ (ac_A Ω0) (lty_loc t0) = Some A1 ∧ AEnvEq B A1 ∧
    FreshPicks Θ S M E (EApp fn locs vs) FD sup ∧ expr_binders r' = sup ∧ ClauseComplete t5 ∧
    (* lem:preservation-ap's hypotheses on [D_step], at the enclosing target pair, derived *)
    Discharged (ac_N Ω0) (ac_N Ω') (ac_U Ω') ∧ (∀ x, x ∈ ac_N Ω' → loc_atom x ≠ loc_atom (lty_loc t0)) ∧
    (* def:reduct-package *)
    ReductPackageAt DD FD b
      (RNode (MkTLabel (RApp ts0 xs0 ef0) (JExp (MkEJ Θ G Ω0 (EApp fn locs vs) t0 Ωc))) ks)
      (MkEJ Θ G Ω0 (EApp fn locs vs) t0 Ωc) (ac_N Ω') (ac_U Ω') S M Θ S M r' E CHole
      (dapp_sd (lty_loc t0) (lty_ty t0) sup)
      (tc_S G) (tc_C G) A1 (ac_N Ω0 ∪ F) (ac_U Ω0) B ∅ t5.
Proof.
  intros Hcfg Hst.
  destruct (dapp_reduct_facts DD FD b Θ S M E fn locs vs τr Θ' S' M' r' Hcfg Hst)
    as (-> & -> & -> & t & G & Ω & l & Ω' & ts0 & xs0 & ef0 & ks & Ω0 & t0 & Ωc & F & A1 & t5 & B &
        Hw & Hs & HΩ0 & HF & HA1 & Hv5 & Hcc5 & Hc5 & HB & HNc & HUc & HAc & Hinv & Hadq & Hgr & Hsb1 & _ &
        Hroot & Hdis & (sup & Hpk & Hbr)).
  pose proof Hw as (HG0 & Hv & Hc & HdisR & _ & _ & (_ & _ & Hswf0 & Hadq0) & _ & (HMk & _ & Hsort & _)).
  assert (Happ := TValid_subtree (DD := DD) (FD := FD) _ _ _ Hv Hs).
  pose proof HΩ0 as (HA & HN & HU).
  (* the call input's facts *)
  assert (Hkey : ∀ x, x ∈ ac_N Ω0 → is_Some (ac_A Ω0 !! pos_region (loc_pos x))).
  { intros x Hx. rewrite HN in Hx. destruct (cfg_pending_keyed DD FD b Θ S M _ τr t G Ω l Ω' Hw x Hx) as [s Hs'].
    pose proof (HA (pos_region (loc_pos x))) as H. rewrite Hs' in H. destruct (ac_A Ω0 !! _); [by eexists|done]. }
  assert (Hpath : ∀ x, x ∈ ac_N Ω0 → PathsReg DD Θ (pos_region (loc_pos x)) (pos_path (loc_pos x))).
  { intros x Hx. rewrite HN in Hx. destruct Hswf0 as (_ & _ & _ & Hnur & _). destruct (Hnur x Hx) as (c & Hcx & _).
    destruct (MRes_TyAt (DD := DD) (Θ := Θ) M x c HMk Hcx) as (τ' & (τR & HR & Ht) & _). exists τR.
    split; [done|]. by eapply TypeAt_PathOf. }
  assert (Hsort0 : AOfSort DD Θ (ac_A Ω0)) by (apply (AOfSort_eq Θ (ac_A Ω)); [by symmetry|done]).
  assert (HΘ : ∀ R, is_Some (ac_A Ω0 !! R) → is_Some (Θ !! R)).
  { intros R [s Hs']. destruct Hadq0 as [Hcov _]. apply Hcov. simpl. left. do 3 right. left.
    pose proof (HA R) as H. rewrite Hs' in H. destruct (ac_A Ω !! R) as [s'|] eqn:ER; [|done].
    exists R, s'. split; [done|by left]. }
  (* T-App's premises at the call node *)
  destruct G as [Γc Σc Cc], Ω0 as [Ac0 Nc0 Uc0], Ωc as [Ac' Nc' Uc']. simpl in *.
  pose proof Happ as Happ'. apply adequacy_App in Happ' as (Hrule & _). simpl in Hrule.
  destruct Hrule as (_ & _ & _ & _ & _ & _ & Hlast & HT & HlN & _ & Hobs & Hoth & _).
  assert (Hlo : lty_loc t0 ∈ locs) by (by eapply elem_of_list_lookup_2).
  destruct (call_out_names fn locs vs (lty_loc t0) Hlo) as [HLe HRe].
  assert (Hsole : ∀ πc, PathOf DD (lty_ty t0) πc → πc ≠ [] → ∀ Lx,
            MkLoc Lx (pos_extend (loc_pos (lty_loc t0)) πc) ∈ Nc0 → Lx = loc_atom (lty_loc t0)).
  { intros πc Hp Hne Lx HLx. exact (proj2 (proj2 (Hoth πc Hp Hne)) Lx HLx). }
  do 3 (split; [done|]).
  exists t, (MkTyCtx Γc Σc Cc), Ω, l, Ω', ts0, xs0, ef0, ks, (MkAlCtx Ac0 Nc0 Uc0), t0, (MkAlCtx Ac' Nc' Uc'),
    F, A1, t5, B, sup. simpl.
  split_and!; try done.
  { (* D_step discharged against the enclosing target pair *)
    destruct HdisR as [HdN HdU]. simpl in HdN, HdU. split; [by rewrite HN|done]. }
  unfold ReductPackageAt. simpl. split_and!.
  - done.
  - apply ThetaExt_refl.
  - done.
  - rewrite Hc5, HNc, HUc. by rewrite union_empty_r_L.
  - intros x Hx. by apply not_elem_of_empty in Hx.
  - intros x _ Hx. by apply not_elem_of_nil in Hx.
  - by rewrite union_empty_r_L.
  - done.
  - done.
  - done.
  - done.
  - done.
  - intros x le H1 H2. by rewrite H2 in H1.
  - intros q Hq. rewrite HNc in Hq.
    eapply dapp_agree_pending; eassumption.
  - intros R HR.
    eapply dapp_agree_roots; eassumption.
  - intros R f π a HR Hf. assert (Hen : AEnvOcc Ac0 (NAtom a) ∨ a = loc_atom (lty_loc t0)) by (eapply dapp_entry_names; eassumption).
    destruct Hen as [H| ->].
    + left. do 3 right. by left.
    + by right; left.
  - intros R HR. by apply not_elem_of_nil in HR.
  - intros q. assert (Hcc : ObsEq DD Θ B Ac' q ∨ (InConeProper DD Θ (loc_pos (lty_loc t0)) q ∧
        ObsAt DD Θ B q (OLoc (MkLoc (loc_atom (lty_loc t0)) q)))) by (eapply dapp_cone_clause; eassumption).
    destruct Hcc as [H|[Hc' Ho]].
    + by left.
    + right; right. by exists (lty_loc t0).
  - intros lout' DB [= <-] HDB _. simpl in HDB. injection HDB as <-.
    exists (MkEJ Θ (MkTyCtx Γc Σc Cc) (MkAlCtx Ac0 Nc0 Uc0) (EApp fn locs vs) t0 (MkAlCtx Ac' Nc' Uc')). split; [done|].
    simpl. rewrite HNc.
    eapply dapp_cone_inv; eassumption.
  - intros DB DB'' jB'' HDB HDB'' HcB. simpl in HDB, HDB''. injection HDB as <-. injection HDB'' as <-.
    rewrite Hc5 in HcB. injection HcB as <-. eexists. split; [done|]. simpl. intros x.
    rewrite elem_of_union, HF. done.
  - intros n ev Hn Hev. rewrite lookup_ge_None_2 in Hev; [done|lia].
  - assert (HL := dapp_local_aenv (DD := DD) (Θ := Θ)). edestruct HL as (L1 & L2 & L3 & L4); [exact HA1|exact HB|exact HAc|exact HLe|exact HRe|].
    split_and!.
    + intros x Hx. set_solver.
    + intros x Hx Hn. by apply Hn in Hx.
    + intros x Hx Hn. apply elem_of_union in Hx as [Hx|Hx]; [done|]. apply HF in Hx as (πc & _ & ->).
      split; [left; done|left; done].
    + intros x Hx Hn. by apply Hn in Hx.
    + intros x le H1 H2. by rewrite H2 in H1.
    + exact L1.
    + exact L2.
    + exact L3.
    + exact L4.
Qed.
