(** * lem:preservation-le, carrying the continuation: renaming and weakening

    lem:preservation-le's paragraph "Carrying the continuation": the
    T-Let's actual continuation derivation [D₂], typed at
    [Θ; (Γ[x ↦ t₁], Σ ∪ {l}, C); Ω₁ ⊢ e₂ : τ̂ ⊣ Ω_o] with [Ω₁] the first
    premise [D₁]'s own output triple (up to [AlCtxEq], T-Let's [mid]), read
    after the actual step [Θ;S;M;E_out[let x = E'[r] in e₂] → Θ'';…] at
    [Θ''] (Lean: [le_carry_rename], [le_carry_weaken],
    [Results/LECarry.lean]; [CRootOK.of_fresh], [Results/LEKeyRestrict.lean]).

    - The renaming ([le_carry_rename]): the step's own renaming
      ([StepRenOf], SoCal.Results.LEScope) applied to [D₂]: the identity;
      lem:rename-atom's [am_tree (repl L L_f)]; or lem:subst-reg's
      [subst_reg_tree R R_f] followed by lem:world-weaken to
      [Θ'' = Θ[R_f ↦ τ]] ([ww_tree]). The result keeps the subject [e₂],
      [Γ[x ↦ t₁]], [Σ ∪ {l}] and [C] exactly (the renamed-from name occurs
      in none of them: scope discipline, the redex's freshness premise),
      renames [D₂]'s input and output allocation contexts and its result
      type by the action, is valid and clause-complete, and its [W],
      [W_all], [FirstRead] and [MustAgree] are [D₂]'s moved by the
      action's position map ([sr_pos]: the identity but for a region).
      Every hypothesis the source states is derived from the actual step,
      [D_step] and its invariant facts; the caller chooses nothing.
    - The structural correspondence: the same addresses, each node's rule
      the action's image of [D₂]'s ([sr_rule]: rule names and premise
      order kept), each node's [C] the action's image of [D₂]'s, and every
      node read at [Θ''] extended by the [letregion]s above it.
    - No functional extensionality: allocation environments are compared
      by their actions ([am_aenv], [kimg]) pointwise, as the source maps
      are; the continuation's input is [D₁]'s output up to [AlCtxEq]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Store Syntax Results.Syntax Names Results.Names Envs Results.Envs
  Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent Results.OutputAtoms Rename Prepare
  Results.Prepare Admission Results.Admission Dynamic Results.Dynamic Results.Descent Results.Inversion
  Results.EnvInConfig Traces Results.Traces Results.TraceMap AtomMap Results.AtomMap RegionMap Results.RegionMap
  Results.RenameAtom Results.SubstReg Results.TraceRename Results.TraceRegion Results.WorldWeaken
  Results.WorldWeakenTraces Results.RegionSupport Results.AllocDomain Results.Weaken Results.LSBridge
  Results.LRBridge Results.LEScope.

(** ** The step renaming's action *)

Definition sr_pos (k : StepRen) (q : Pos) : Pos :=
  match k with SR_region R Rf => rg_pos (rrepl R Rf) q | _ => q end.
Definition sr_locset (k : StepRen) (X : LocSet) : LocSet :=
  match k with SR_id => X | SR_atom L Lf => am_locset (repl L Lf) X | SR_region R Rf => rg_locset (rrepl R Rf) X end.
Definition sr_cenv (k : StepRen) (C : CEnv) : CEnv :=
  match k with SR_id => C | SR_atom L Lf => am_cenv (repl L Lf) C | SR_region R Rf => rg_cenv (rrepl R Rf) C end.
Definition sr_aenv (k : StepRen) (A : AEnv) : AEnv :=
  match k with SR_id => A | SR_atom L Lf => am_aenv (repl L Lf) A | SR_region R Rf => rg_aenv (rrepl R Rf) A end.
Definition sr_alctx (k : StepRen) (Ω : AlCtx) : AlCtx :=
  MkAlCtx (sr_aenv k (ac_A Ω)) (sr_locset k (ac_N Ω)) (sr_locset k (ac_U Ω)).
Definition sr_lty (k : StepRen) (t : LTy) : LTy :=
  match k with SR_id => t | SR_atom L Lf => am_lty (repl L Lf) t | SR_region R Rf => rg_lty (rrepl R Rf) t end.
Definition sr_rule (k : StepRen) (r : TRule) : TRule :=
  match k with SR_id => r | SR_atom L Lf => am_rule (repl L Lf) r | SR_region R Rf => rg_rule (rrepl R Rf) r end.

(** The renamed continuation tree, read at the step's [Θ'']. *)
Definition sr_tree (k : StepRen) (Θ'' : Theta) (t : rtree TLabel) : rtree TLabel :=
  match k with
  | SR_id => t
  | SR_atom L Lf => am_tree (repl L Lf) t
  | SR_region R Rf => ww_tree Θ'' (subst_reg_tree R Rf t)
  end.

Lemma sr_alctx_id Ω : sr_alctx SR_id Ω = Ω.
Proof. by destruct Ω. Qed.

Lemma JC_am f J : JC (am_judg f J) = am_cenv f <$> JC J.
Proof. by destruct J as [[? []]|[? ? []]|[]|[]]. Qed.

Lemma JC_rg h Θ' J : JC (rg_judg h Θ' J) = rg_cenv h <$> JC J.
Proof. by destruct J as [[? []]|[? ? []]|[]|[]]. Qed.

Lemma JC_ww Θ' J : JC (ww_judg Θ' J) = JC J.
Proof. by destruct J as [[]|[]|[]|[]]. Qed.

Lemma theta_ext_none R Rf Θ : Θ !! R = None → theta_ext R Rf Θ = Θ.
Proof. intros H. unfold theta_ext. by rewrite H. Qed.

(** ** Freshness at the continuation's inputs *)

(** (The reading of [Results.CallCensus]'s lemma of the same shape.) *)
Lemma le_locset_names_union_singleton (X : LocSet) l n :
  n ∈ locset_names (X ∪ {[l]}) → n ∈ locset_names X ∨ n ∈ loc_names l.
Proof.
  intros (l' & Hl' & Hn)%elem_of_locset_names. apply elem_of_union in Hl' as [Hl'|Hl'].
  - left. apply elem_of_locset_names. by exists l'.
  - apply elem_of_singleton in Hl' as ->. by right.
Qed.

(** A name off the whole [let], off its six inputs and off [D₁]'s output
    names is off the continuation's six inputs. *)
Lemma le_cont_static Γ Σ C Ω Ωin x t1 e1 e2 O1 Ω2 a :
  sort_of a ≠ 2 → a ∉ expr_names (ELet x t1 e1 e2) → ¬ StaticOcc (MkTyCtx Γ Σ C) Ω a → AlCtxEq Ωin Ω →
  (OutOcc O1 a → a ∈ expr_names e1 ∨ StaticOcc (MkTyCtx Γ Σ C) Ωin a) → AlCtxEq Ω2 O1 →
  ¬ StaticOcc (MkTyCtx (<[x := t1]> Γ) (Σ ∪ {[lty_loc t1]}) C) Ω2 a.
Proof.
  intros Hs Hlet HS HΩ Hout HΩ2 Hocc.
  assert (Hlt : a ∈ lty_names t1 → False) by (intros H; apply Hlet; cbn [expr_names]; set_solver).
  assert (He1 : a ∈ expr_names e1 → False) by (intros H; apply Hlet; cbn [expr_names]; set_solver).
  assert (HO : OutOcc Ω2 a → False).
  { intros Ho. apply (OutOcc_proper Ω2 O1) in Ho; [|done]. destruct (Hout Ho) as [H|H]; [by apply He1|].
    apply HS. by apply (StaticOcc_same _ _ Ωin). }
  unfold StaticOcc in Hocc. simpl in Hocc. destruct Hocc as [H|[H|[H|H]]].
  - apply tenv_names_insert in H as [->|[H|H]]; [done|by apply Hlt|]. apply HS. by left.
  - apply le_locset_names_union_singleton in H as [H|H]; [apply HS; by right; left|by apply Hlt].
  - apply HS. by right; right; left.
  - apply HO. unfold OutOcc. done.
Qed.

(** Derivation freshness for a region from the root's: a region off [dom
    Θ], the subject, the six inputs and the declarations is off every
    judgment, rule datum and local region typing environment of a valid
    clause-complete derivation (the general form of PreservationLR's
    [lr_body_fresh]). *)
Lemma derivfresh_of_root DD FD Θ G Ω e τ̂ Ω' Rf k :
  Θ !! Rf = None → NRegion Rf ∉ expr_names e → ¬ StaticOcc G Ω (NRegion Rf) → NRegion Rf ∉ fundecls_names FD →
  TValid DD FD k → ClauseComplete k → tconcl k = JExp (MkEJ Θ G Ω e τ̂ Ω') → DerivFresh (NRegion Rf) k.
Proof.
  intros HΘf Hef HSf HFDf Hvk Hcck Hck.
  assert (Hno : ∀ p lab, label_at k p = Some lab → ¬ LabNOcc lab (NRegion Rf)).
  { intros p lab Hl Ho. pose proof (tree_regions (DD := DD) (FD := FD) k Hvk Hcck ltac:(by rewrite Hck) p lab Rf Hl Ho)
      as Hin. rewrite Hck in Hin. simpl in Hin. destruct Hin as [Hin|[Hin|Hin]]; [by apply Hef|by apply HSf|done]. }
  intros p lab Hl. split; [by apply (Hno p lab)|]. intros R' [= <-].
  refine (theta_fresh_nodes DD FD Rf k Hvk Hno _ p lab Hl). by rewrite Hck.
Qed.

(** ** The renaming step *)

Section rename.
  Context (DD : Decls) (FD : list FunDecl) (Hwf : WfDecl DD).

  (** The T-Let's two premises, the continuation's input being the first
      premise's output (both are T-Let's [mid] up to [AlCtxEq]). *)
  Lemma le_let_parts D Θ Γ Σ C Ω x t1 e1 e2 τ̂ Ωo :
    TValid DD FD D → ClauseComplete D → tconcl D = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 e1 e2) τ̂ Ωo) →
    ∃ mid D1 D2 Ωin O1 Ω1 Ωo2,
      D = RNode (MkTLabel (RLet mid) (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 e1 e2) τ̂ Ωo))) [D1; D2] ∧
      TValid DD FD D1 ∧ ClauseComplete D1 ∧ tconcl D1 = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ωin e1 t1 O1) ∧
      TValid DD FD D2 ∧ ClauseComplete D2 ∧
      tconcl D2 = JExp (MkEJ Θ (MkTyCtx (<[x := t1]> Γ) (Σ ∪ {[lty_loc t1]}) C) Ω1 e2 τ̂ Ωo2) ∧
      AlCtxEq Ωin Ω ∧ AlCtxEq Ω1 O1 ∧ AlCtxEq Ωo2 Ωo.
  Proof.
    intros Hv Hcc Hc. destruct (tinv_let D Θ Γ Σ C Ω x t1 e1 e2 τ̂ Ωo Hv Hc) as (mid & D1 & D2 & -> & Hv1 & Hv2 & H1 & H2).
    apply ExpPrem_inv in H1 as (G1 & A1 & N1 & U1 & O1 & Hc1 & <- & HA1 & HN1 & HU1 & HO1).
    apply ExpPrem_inv in H2 as (G2 & A2 & N2 & U2 & Oo2 & Hc2 & <- & HA2 & HN2 & HU2 & HOo2).
    exists mid, D1, D2, (MkAlCtx A1 N1 U1), O1, (MkAlCtx A2 N2 U2), Oo2. split_and!; try done.
    - by eapply (ClauseComplete_child _ _ 0).
    - by eapply (ClauseComplete_child _ _ 1).
    - destruct HO1 as (HOA & HON & HOU). unfold AlCtxEq. split_and!; simpl.
      + by rewrite <-HA2, HOA.
      + by rewrite <-HN2, HON.
      + by rewrite <-HU2, HOU.
  Qed.

  (** lem:preservation-le's renaming of the continuation, at the actual
      step and the actual T-Let [D] of [let x : t₁ = E'[r] in e₂] standing
      at the whole expression's context [E_out]. *)
  Theorem le_carry_rename Θ S M Eout x t1 E' r e2 Θ'' S'' M'' r'' Γ Σ C Ω τ̂ Ωo D Lb Rb :
    BasicStep DD FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' S'' M'' r'' →
    TValid DD FD D → ClauseComplete D →
    tconcl D = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 (fill E' r) e2) τ̂ Ωo) →
    SinglyBoundAgainst (ELet x t1 (fill E' r) e2) FD Lb Rb →
    Grounded (MkTyCtx Γ Σ C) Ω M (fill Eout (ELet x t1 (fill E' r) e2)) FD →
    ∃ k mid D1 D2 Ωin O1 Ω1 Ωo2,
      StepRenOf FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' M'' r'' k ∧
      D = RNode (MkTLabel (RLet mid) (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 (fill E' r) e2) τ̂ Ωo))) [D1; D2] ∧
      tconcl D1 = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ωin (fill E' r) t1 O1) ∧
      tconcl D2 = JExp (MkEJ Θ (MkTyCtx (<[x := t1]> Γ) (Σ ∪ {[lty_loc t1]}) C) Ω1 e2 τ̂ Ωo2) ∧
      AlCtxEq Ωin Ω ∧ AlCtxEq Ω1 O1 ∧ AlCtxEq Ωo2 Ωo ∧
      TValid DD FD (sr_tree k Θ'' D2) ∧ ClauseComplete (sr_tree k Θ'' D2) ∧
      tconcl (sr_tree k Θ'' D2) =
        JExp (MkEJ Θ'' (MkTyCtx (<[x := t1]> Γ) (Σ ∪ {[lty_loc t1]}) C) (sr_alctx k Ω1) e2 (sr_lty k τ̂)
                (sr_alctx k Ωo2)) ∧
      (∀ q', W DD (sr_tree k Θ'' D2) q' ↔ ∃ q, q' = sr_pos k q ∧ W DD D2 q) ∧
      (∀ q', W_all DD (sr_tree k Θ'' D2) q' ↔ ∃ q, q' = sr_pos k q ∧ W_all DD D2 q) ∧
      (∀ q', FirstRead DD (sr_tree k Θ'' D2) q' ↔ ∃ q, q' = sr_pos k q ∧ FirstRead DD D2 q) ∧
      (∀ q', MustAgree DD (sr_tree k Θ'' D2) q' ↔ ∃ q, q' = sr_pos k q ∧ MustAgree DD D2 q) ∧
      (∀ p, IsNode (sr_tree k Θ'' D2) p ↔ IsNode D2 p) ∧
      (∀ p lab, label_at D2 p = Some lab → ∃ lab', label_at (sr_tree k Θ'' D2) p = Some lab' ∧
         lrule lab' = sr_rule k (lrule lab) ∧ JC (lconcl lab') = sr_cenv k <$> JC (lconcl lab)).
  Proof.
    intros Hstep Hv Hcc Hc Hsb Hg.
    destruct (step_ren_exists DD FD _ _ _ _ _ _ _ _ _ Hstep) as [k Hk].
    destruct (le_let_parts D Θ Γ Σ C Ω x t1 (fill E' r) e2 τ̂ Ωo Hv Hcc Hc)
      as (mid & D1 & D2 & Ωin & O1 & Ω1 & Ωo2 & -> & Hv1 & Hcc1 & Hc1 & Hv2 & Hcc2 & Hc2 & HΩin & HΩ1 & HΩo2).
    exists k, mid, D1, D2, Ωin, O1, Ω1, Ωo2. do 7 (split; [done|]).
    set (e1 := fill E' r) in *.
    destruct k as [|L Lf|R Rf]; simpl in Hk.
    - (* the identity *)
      destruct Hk as (-> & _ & _). rewrite !sr_alctx_id. simpl. split_and!; try done.
      all: try (intros q'; split; [intros H; by exists q'|by intros (q & -> & H)]).
      intros p lab Hl. exists lab. split_and!; [done|done|]. by destruct (JC (lconcl lab)).
    - (* an atom, [L ↦ L_f] *)
      destruct Hk as (-> & ρ & le & e0 & c & -> & _ & _ & Hfr).
      destruct (le_scope FD Lb Rb x t1 _ e2 (NAtom L) Hsb (le_from_binder_atom E' L ρ le e0) ltac:(done))
        as (HLt & HLe2 & HLb2).
      pose proof (le_redex_fresh_atom D1 Θ (MkTyCtx Γ Σ C) Ωin E' L ρ le e0 t1 O1 Hv1 Hc1) as (HΓ & HΣ & HC & _).
      destruct (le_target_fresh FD Θ S M Eout x t1 E' e2 _ (NAtom Lf) (MkTyCtx Γ Σ C) Ω Hfr ltac:(done) Hg)
        as (HSf & Hletf & _ & _).
      assert (HLf2 : NAtom Lf ∉ expr_names e2) by (intros H; apply Hletf; cbn [expr_names]; set_solver).
      assert (HSf2 : ¬ StaticOcc (MkTyCtx (<[x := t1]> Γ) (Σ ∪ {[lty_loc t1]}) C) Ω1 (NAtom Lf)).
      { apply (le_cont_static Γ Σ C Ω Ωin x t1 e1 e2 O1 Ω1 (NAtom Lf)); try done.
        intros Ho. destruct (lem_output_atoms (DD := DD) (FD := FD) D1 Θ _ Ωin _ t1 O1 Hwf Hv1 Hcc1 Hc1 Lf Ho)
          as [H|H]; [by left|by right]. }
      destruct (lem_mustagree_rename_atom DD FD L Lf D2 Θ _ Ω1 e2 τ̂ Ωo2 Hv2 Hcc2 Hc2 HLf2 HSf2)
        as (Hv' & Hcc' & HW & HWa & HF & HMA).
      destruct (lem_rename_atom_textual DD FD L Lf D2 Θ _ Ω1 e2 τ̂ Ωo2 Hv2 Hcc2 Hc2 HLf2 HSf2) as (_ & _ & Hc').
      assert (Hl1 : loc_atom (lty_loc t1) ≠ L) by (intros <-; apply HLt; unfold lty_names, loc_names; set_solver).
      assert (HG : am_tyctx (repl L Lf) (MkTyCtx (<[x := t1]> Γ) (Σ ∪ {[lty_loc t1]}) C) =
                   MkTyCtx (<[x := t1]> Γ) (Σ ∪ {[lty_loc t1]}) C).
      { unfold am_tyctx. simpl. f_equal.
        - unfold am_tenv. rewrite fmap_insert. fold (am_tenv (repl L Lf) Γ). rewrite am_lty_fix, am_tenv_fix; done.
        - apply am_locset_fix. intros H. apply le_locset_names_union_singleton in H as [H|H]; [by apply HΣ|].
          unfold loc_names, pos_names in H. apply elem_of_cons in H as [[= ?]|H]; [done|].
          apply elem_of_list_singleton in H. discriminate.
        - by apply am_cenv_fix. }
      simpl. split_and!.
      + done.
      + done.
      + rewrite Hc', HG, am_expr_fix; done.
      + intros q'. rewrite HW. split; [intros H; by exists q'|by intros (q & -> & H)].
      + intros q'. rewrite HWa. split; [intros H; by exists q'|by intros (q & -> & H)].
      + intros q'. rewrite HF. split; [intros H; by exists q'|by intros (q & -> & H)].
      + intros q'. rewrite HMA. split; [intros H; by exists q'|by intros (q & -> & H)].
      + intros p. apply IsNode_am.
      + intros p lab Hl. exists (am_lab (repl L Lf) lab). rewrite label_at_am, Hl. split_and!; [done|done|].
        apply JC_am.
    - (* a region, [R ↦ R_f], then [Θ[R_f ↦ τ]] *)
      destruct Hk as (τ & e0 & -> & -> & _ & Hfr).
      destruct (le_scope FD Lb Rb x t1 _ e2 (NRegion R) Hsb (le_from_binder_region E' R τ e0) ltac:(done))
        as (HRt & HRe2 & HRb2).
      destruct (le_redex_fresh_region D1 Θ (MkTyCtx Γ Σ C) Ωin E' R τ e0 t1 O1 Hv1 Hc1)
        as (HΘR & HΓ & HΣ & HC & _).
      destruct (le_target_fresh FD Θ S M Eout x t1 E' e2 _ (NRegion Rf) (MkTyCtx Γ Σ C) Ω Hfr ltac:(done) Hg)
        as (HSf & Hletf & HFDf & HΘf).
      specialize (HΘf Rf eq_refl).
      assert (HRf2 : NRegion Rf ∉ expr_names e2) by (intros H; apply Hletf; cbn [expr_names]; set_solver).
      assert (HSf2 : ¬ StaticOcc (MkTyCtx (<[x := t1]> Γ) (Σ ∪ {[lty_loc t1]}) C) Ω1 (NRegion Rf)).
      { apply (le_cont_static Γ Σ C Ω Ωin x t1 e1 e2 O1 Ω1 (NRegion Rf)); try done.
        intros Ho. pose proof (tree_regions (DD := DD) (FD := FD) D1 Hv1 Hcc1 ltac:(by rewrite Hc1)) as Hrg.
        pose proof (out_root (FD := FD) D1 Θ _ Ωin _ t1 O1 Rf Hrg Hc1 (or_introl Ho)) as Hin.
        rewrite Hc1 in Hin. simpl in Hin. destruct Hin as [H|[H|H]]; [by left|by right|done]. }
      pose proof (derivfresh_of_root DD FD Θ _ Ω1 e2 τ̂ Ωo2 Rf D2 HΘf HRf2 HSf2 HFDf Hv2 Hcc2 Hc2) as Hdf.
      destruct (lem_mustagree_rename_region DD FD R Rf D2 Θ _ Ω1 e2 τ̂ Ωo2 Hv2 Hcc2 Hc2 Hdf HFDf HΘf)
        as (Hv' & Hcc' & HW & HWa & HF & HMA).
      destruct (lem_subst_reg DD FD R Rf D2 Θ _ Ω1 e2 τ̂ Ωo2 Hv2 Hc2 Hdf HFDf HΘf) as (_ & Hc').
      rewrite theta_ext_none in Hc' by done.
      assert (Hl1 : pos_region (loc_pos (lty_loc t1)) ≠ R)
        by (intros <-; apply HRt; unfold lty_names, loc_names, pos_names; set_solver).
      assert (HG0 : rg_tyctx (rrepl R Rf) (MkTyCtx Γ Σ C) = MkTyCtx Γ Σ C).
      { apply rg_tyctx_fix. intros Ho. unfold StaticOcc in Ho. simpl in Ho.
        destruct Ho as [H|[H|[H|[(R' & s & Hs & _)|[H|H]]]]]; [by apply HΓ|by apply HΣ|by apply HC| | |];
          [by rewrite lookup_empty in Hs|set_solver|set_solver]. }
      unfold rg_tyctx in HG0. simpl in HG0. injection HG0 as HGΓ HGΣ HGC.
      assert (HG : rg_tyctx (rrepl R Rf) (MkTyCtx (<[x := t1]> Γ) (Σ ∪ {[lty_loc t1]}) C) =
                   MkTyCtx (<[x := t1]> Γ) (Σ ∪ {[lty_loc t1]}) C).
      { unfold rg_tyctx. simpl. f_equal; [|apply rg_locset_fix|done].
        - unfold rg_tenv. rewrite fmap_insert. fold (rg_tenv (rrepl R Rf) Γ). rewrite rg_lty_fix, HGΓ; done.
        - intros H. apply le_locset_names_union_singleton in H as [H|H]; [by apply HΣ|].
          unfold loc_names, pos_names in H. apply elem_of_cons in H as [H|H]; [discriminate|].
          apply elem_of_list_singleton in H. injection H as ?. by apply Hl1. }
      rewrite HG, rg_expr_fix in Hc' by done.
      assert (Hext : ThetaExt Θ (<[Rf := τ]> Θ)).
      { intros R0 τ0 H0. rewrite lookup_insert_ne; [done|]. intros ->. by rewrite HΘf in H0. }
      assert (Hnew : NewAvoid Θ (<[Rf := τ]> Θ) (expr_binders e2)).
      { intros R0 H0 [τ1 H1]. destruct (decide (R0 = Rf)) as [->|Hne].
        - intros Hb. by apply HRf2, expr_binders_names.
        - rewrite lookup_insert_ne in H1 by done. by rewrite H0 in H1. }
      destruct (lem_world_weaken DD FD (subst_reg_tree R Rf D2) Θ (<[Rf := τ]> Θ) _ _ e2 _ _ Hv' Hc' Hext Hnew)
        as (Hvw & Hcw & HNw & Hlw & _ & _ & Hccw).
      assert (Hextr : ThetaExt (judg_theta (tconcl (subst_reg_tree R Rf D2))) (<[Rf := τ]> Θ)) by (by rewrite Hc').
      destruct (lem_world_weaken_traces DD FD (subst_reg_tree R Rf D2) (<[Rf := τ]> Θ) Hv' Hextr)
        as (HWw & HWaw & HFw & HMAw).
      simpl. split_and!.
      + done.
      + by apply Hccw.
      + done.
      + intros q'. by rewrite HWw, HW.
      + intros q'. by rewrite HWaw, HWa.
      + intros q'. by rewrite HFw, HF.
      + intros q'. by rewrite HMAw, HMA.
      + intros p. rewrite HNw. unfold subst_reg_tree. apply IsNode_rg.
      + intros p lab Hl. unfold subst_reg_tree in *.
        destruct (label_at_rg (rrepl R Rf) D2 (theta_ext R Rf (judg_theta (tconcl D2))) p lab Hl) as (Θp & Hl').
        destruct (Hlw p _ Hl') as (lab' & Hl'' & Hr & Hj). exists lab'. split_and!; [done| |].
        * rewrite Hr. done.
        * rewrite Hj, JC_ww. apply JC_rg.
  Qed.
End rename.
