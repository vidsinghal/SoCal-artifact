(** * lem:preservation-le: the inner package linked to the actual step, and continuation carry

    [le_carry] ([SoCal.Results.LEWeaken]) takes the inner package's [Σ₁''],
    [C₁''] in de-renamed form and the step's fresh lists as premises. Here
    they are derived from the inner package itself, linked to the actual
    step by [StepMeta] (SoCal.Results.StepMeta) — a standalone
    [ReductPackageAt] for a freely supplied [StepData] would not do, its
    data describing no step.

    - Projections of [ReductPackageAt] ([rpa_*]): rp:senv, rp:cenv's two
      halves, rp:pending, rp:local's sets and constraint clauses.
    - Bridges ([step_meta_of_*]): each per-rule relation the package
      theorems export, with the step, is the link.
    - Pending rows through restriction ([PendUp_rs], [rs_focus]): the
      restriction [rs_tree] changes allocation environments only, so the
      restricted node and the original node at the same address carry the
      same judgment but for [A] — the same [Θ], subject, [N] in and out,
      rule (an Advance-Tags node its chain root and tags), and the same
      pending-update rows. [le_focus_addr]: the inner focus sits at
      [ctx_addr E'] in [D₁] and at [0 :: ctx_addr E'] in the T-Let [D]
      (inner and outer depths explicit). This prepares let-package
      assembly; it does not build the outer package.
    - [le_carry_linked]: [le_carry]'s continuation renaming and weakening
      from the actual T-Let, the actual step at the whole expression with
      its linked metadata, and the linked inner package at a restriction
      [rs_tree Q' D₁] of the actual first premise, for any [Q'] (the [le_Q]
      restriction is one instance; the theorem does not fix it, and its
      hypotheses on [D₁]'s own conclusion are documentary). The package's
      renaming is the step's ([step_meta_ren]); it fixes [Σ] and [C] (the
      redex's freshness, [sd_ren_fix]); its added [C] entry is the
      contracted [letloc]'s own at the step's new key ([step_meta_bound]);
      its fresh lists are fresh at the step ([step_meta_fresh]); its local
      provenance is read against [E'[r]], the inner package's subject. The
      package's reduct [e₁''] and derivation [D''] are not tied to the
      step's reduct here (the link is through the step data and the shared
      [Θ''], [S''], [M'']); nothing read here depends on them, and
      let-layer assembly will need [e₁'' = E'[r'']].
      **Remaining premise:** the T-App value
      restriction ([TAppNoPred]) — lem:preservation-le's value-site
      argument, discharged by [le_tapp_nopred] in [SoCal.Results.LEValue]
      ([le_carry_rooted] is the carry without the premise).
      Allocation reconciliation, the restoration of [Q'] and allocation
      transport are in [SoCal.Results.LERestore] and
      [SoCal.Results.LEReconcile]; nothing here reconstructs the
      continuation's package. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Store Syntax Results.Syntax Names Results.Names Envs Results.Envs
  Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent Admission Rename Prepare Results.Prepare Dynamic
  Results.Dynamic Package Traces Results.Traces Results.Weaken Results.Restriction Results.Descent
  Results.LSBridge Results.LTBridge Results.LFBridge Results.LABridge Results.LRBridge Results.CABridge
  Results.PreservationLV Results.PreservationDC Results.Rooted Results.LEScope Results.LECarry Results.LEKeyRestrict
  Results.LEWeaken Results.StepMeta.

(** ** Projections of the package *)

Section proj.
  Context (DD : Decls) (FD : list FunDecl) (b : Boot) (Dstep : rtree TLabel) (J : EJ) (Ntgt Utgt : LocSet)
    (S : Store) (M : MEnv) (Θ'' : Theta) (S'' : Store) (M'' : MEnv) (e'' : Expr) (Fout E : Ctx) (sd : StepData)
    (Σ'' : LocSet) (C'' : CEnv) (A'' : AEnv) (N'' U'' : LocSet) (A''' : AEnv) (V : LocSet) (D'' : rtree TLabel).
  Context (H : ReductPackageAt DD FD b Dstep J Ntgt Utgt S M Θ'' S'' M'' e'' Fout E sd Σ'' C'' A'' N'' U'' A''' V D'').

  Local Ltac proj := unfold ReductPackageAt, LocallyProvided in H; cbv zeta in H; decompose [and] H; assumption.

  Lemma rpa_senv : rn_locset (sd_ren sd) (tc_S (ej_ty J)) ⊆ Σ''.
  Proof. proj. Qed.

  Lemma rpa_cenv_keep : ∀ l le, rn_cenv (sd_ren sd) (tc_C (ej_ty J)) !! l = Some le → C'' !! l = Some le.
  Proof. proj. Qed.

  Lemma rpa_cenv_new : ∀ l le, C'' !! l = Some le → rn_cenv (sd_ren sd) (tc_C (ej_ty J)) !! l = None →
    sd_bound sd = Some (l, le).
  Proof. proj. Qed.

  Lemma rpa_local_sets : ∀ l, l ∈ Σ'' → l ∉ rn_locset (sd_ren sd) (tc_S (ej_ty J)) →
    LocLocal (ej_e J) (sd_atoms sd) (sd_regions sd) l.
  Proof. proj. Qed.

  Lemma rpa_local_cenv : ∀ l le, C'' !! l = Some le → rn_cenv (sd_ren sd) (tc_C (ej_ty J)) !! l = None →
    LocLocal (ej_e J) (sd_atoms sd) (sd_regions sd) l ∧
    ∀ n, n ∈ locexpr_names le → (∀ a, n = NAtom a → AtomLocal (ej_e J) (sd_atoms sd) a) ∧
      (∀ R, n = NRegion R → RegionLocal (ej_e J) (sd_regions sd) R).
  Proof. proj. Qed.

  Lemma rpa_pending : ∀ DB DB'' jB'', subtree_at Dstep (ctx_addr E) = Some DB → subtree_at D'' (ctx_addr E) = Some DB'' →
    tconcl DB'' = JExp jB'' → PendUp DD (sd_row sd) DB (ac_N (ej_in jB'')).
  Proof. proj. Qed.
End proj.

(** ** Bridges: the per-rule links the package theorems export *)

Section bridges.
  Context (DD : Decls) (FD : list FunDecl) (Θ : Theta) (S : Store) (M : MEnv) (E : Ctx) (r : Expr)
    (Θ' : Theta) (S' : Store) (M' : MEnv) (r' : Expr) (sd : StepData).
  Context (Hst : BasicStep DD FD Θ S M E r Θ' S' M' r').

  Lemma step_meta_of_lv : LetValStepOf FD Θ S M E r r' sd → StepMeta DD FD Θ S M E r Θ' S' M' r' sd.
  Proof. intros H. split; [done|]. by left. Qed.
  Lemma step_meta_of_lr : LetRegionStepOf Θ Θ' r r' sd → StepMeta DD FD Θ S M E r Θ' S' M' r' sd.
  Proof. intros H. split; [done|]. by right; left. Qed.
  Lemma step_meta_of_ls : StartStepOf M M' r r' sd → StepMeta DD FD Θ S M E r Θ' S' M' r' sd.
  Proof. intros H. split; [done|]. by do 2 right; left. Qed.
  Lemma step_meta_of_lt : TagsStepOf M M' r r' sd → StepMeta DD FD Θ S M E r Θ' S' M' r' sd.
  Proof. intros H. split; [done|]. by do 3 right; left. Qed.
  Lemma step_meta_of_lf : FieldStepOf M M' r r' sd → StepMeta DD FD Θ S M E r Θ' S' M' r' sd.
  Proof. intros H. split; [done|]. by do 4 right; left. Qed.
  Lemma step_meta_of_la : AfterStepOf M M' r r' sd → StepMeta DD FD Θ S M E r Θ' S' M' r' sd.
  Proof. intros H. split; [done|]. by do 5 right; left. Qed.
  Lemma step_meta_of_dc : DataStepOf DD Θ S M r r' S' sd → StepMeta DD FD Θ S M E r Θ' S' M' r' sd.
  Proof. intros H. split; [done|]. by do 6 right; left. Qed.
  Lemma step_meta_of_ca Lfs : CaseStepOf DD FD Θ S M E r r' (ca_sd Lfs) → CasePicks M M' Lfs →
    StepMeta DD FD Θ S M E r Θ' S' M' r' (ca_sd Lfs).
  Proof. intros H Hp. split; [done|]. do 7 right; left. split; [done|]. by exists Lfs. Qed.
  Lemma step_meta_of_ap : DAppStepOf FD r r' sd → StepMeta DD FD Θ S M E r Θ' S' M' r' sd.
  Proof. intros H. split; [done|]. by do 8 right. Qed.
End bridges.

(** ** Pending rows and the focus through restriction *)

Lemma rs_rule_tags Q r τs L0 : rs_rule Q r = RTags τs L0 ↔ r = RTags τs L0.
Proof. destruct r; simpl; split; intros H; congruence. Qed.

(** Restriction keeps every pending-update row: it changes allocation
    environments only. *)
Theorem PendUp_rs DD Q row t N'' : PendUp DD row (rs_tree Q t) N'' ↔ PendUp DD row t N''.
Proof.
  destruct t as [[r J] ks]. rewrite rs_tree_node. unfold PendUp, rs_lab. simpl.
  destruct J as [[Θ G Ω e τ Ω']|[]|[]|[]]; simpl; [|split; intros (j' & Hj & _); unfold tconcl in Hj; simpl in Hj; discriminate..].
  split; intros (j' & Hj & Hr); unfold tconcl in Hj; simpl in Hj; inversion Hj; subst j'.
  - exists (MkEJ Θ G Ω e τ Ω'). split; [unfold tconcl; done|]. simpl in *. destruct row; try done.
    destruct Hr as (τs & L0 & ks' & l & l' & K & e0 & Hn & He & Hx). injection Hn as Hrr _.
    apply rs_rule_tags in Hrr as ->. exists τs, L0, ks, l, l', K, e0. by split_and!.
  - exists (MkEJ Θ G (rs_al Q Ω) e τ (rs_al Q Ω')). split; [unfold tconcl; done|]. simpl in *. destruct row; try done.
    destruct Hr as (τs & L0 & ks' & l & l' & K & e0 & Hn & He & Hx). injection Hn as -> ->.
    exists τs, L0, (rs_tree Q <$> ks'), l, l', K, e0. by split_and!.
Qed.

(** The restricted tree's node at an address is the restriction of the
    original's there: the same rule (an Advance-Tags node its chain root
    [L₀] and tags), the same [Θ], context, subject and located type, the
    same pending and consumable sets in and out; only the allocation
    environments lose [Q]'s keys. *)
Theorem rs_focus DD Q t p u' :
  subtree_at (rs_tree Q t) p = Some u' →
  ∃ u, subtree_at t p = Some u ∧ u' = rs_tree Q u ∧ tconcl u' = rs_judg Q (tconcl u) ∧
    lrule (rlabel u') = rs_rule Q (lrule (rlabel u)) ∧
    (∀ τs L0, lrule (rlabel u') = RTags τs L0 ↔ lrule (rlabel u) = RTags τs L0) ∧
    (∀ row N'', PendUp DD row u' N'' ↔ PendUp DD row u N'').
Proof.
  rewrite subtree_at_rs. destruct (subtree_at t p) as [u|]; [|done]. intros [= <-]. exists u.
  split_and!; [done|done|apply tconcl_rs|by destruct u|intros τs L0; destruct u; simpl; apply rs_rule_tags|].
  intros row N''. apply PendUp_rs.
Qed.

(** The inner focus's address in the T-Let: one link deeper than [D₁]'s. *)
Lemma le_focus_addr (lab : TLabel) (D1 D2 : rtree TLabel) x t1 E' e2 :
  subtree_at (RNode lab [D1; D2]) (ctx_addr (CLet x t1 E' e2)) = subtree_at D1 (ctx_addr E').
Proof. done. Qed.

(** The inner package's pending-update row (rp:pending, read at the
    restricted first premise's focus [ctx_addr E']) holds of the original
    first premise's node at the same address, and that node is the T-Let's
    at [ctx_addr (let x = E' in e₂)] — one link deeper. *)
Corollary le_pending_transfer DD FD b lab D1 D2 Q' J Ntgt Utgt S M Θ'' S'' M'' e'' Fout x t1 E' e2 sd
    Σ'' C'' A'' N'' U'' A''' V D'' DB DB'' jB'' :
  ReductPackageAt DD FD b (rs_tree Q' D1) J Ntgt Utgt S M Θ'' S'' M'' e'' Fout E' sd Σ'' C'' A'' N'' U'' A''' V D'' →
  subtree_at (rs_tree Q' D1) (ctx_addr E') = Some DB → subtree_at D'' (ctx_addr E') = Some DB'' → tconcl DB'' = JExp jB'' →
  ∃ u, subtree_at D1 (ctx_addr E') = Some u ∧ DB = rs_tree Q' u ∧
    subtree_at (RNode lab [D1; D2]) (ctx_addr (CLet x t1 E' e2)) = Some u ∧
    PendUp DD (sd_row sd) u (ac_N (ej_in jB'')) ∧ PendUp DD (sd_row sd) DB (ac_N (ej_in jB'')).
Proof.
  intros Hpkg HDB HDB'' Hj.
  pose proof (rpa_pending _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpkg DB DB'' jB'' HDB HDB'' Hj) as Hp.
  destruct (rs_focus DD Q' D1 (ctx_addr E') DB HDB) as (u & Hu & -> & _ & _ & _ & Hpu).
  exists u. split_and!; [done|done|by rewrite le_focus_addr|by apply Hpu|done].
Qed.

(** ** Continuation carry from the linked inner package *)

Section carry.
  Context (DD : Decls) (FD : list FunDecl) (Hwf : WfDecl DD).

  Theorem le_carry_linked b Θ S M Eout x t1 E' r e2 Θ'' S'' M'' r'' Γ Σ C Ω τ̂ Ωo D Lb Rb sd
      Q' D1 Ωin O1 Ntgt Utgt e1'' Σ'' C'' A'' N'' U'' A''' V D'' :
    (* the actual step at the whole expression, with its linked metadata *)
    StepMeta DD FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' S'' M'' r'' sd →
    (* the actual T-Let and its preservation facts *)
    TValid DD FD D → ClauseComplete D →
    tconcl D = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 (fill E' r) e2) τ̂ Ωo) →
    SinglyBoundAgainst (ELet x t1 (fill E' r) e2) FD Lb Rb →
    Grounded (MkTyCtx Γ Σ C) Ω M (fill Eout (ELet x t1 (fill E' r) e2)) FD →
    (* the inner package at a restricted first premise [rs_tree Q' D₁] *)
    subtree_at D [0] = Some D1 → tconcl D1 = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ωin (fill E' r) t1 O1) →
    ReductPackageAt DD FD b (rs_tree Q' D1) (MkEJ Θ (MkTyCtx Γ Σ C) (rs_al Q' Ωin) (fill E' r) t1 (rs_al Q' O1))
      Ntgt Utgt S M Θ'' S'' M'' e1'' (ctx_comp Eout (CLet x t1 CHole e2)) E' sd Σ'' C'' A'' N'' U'' A''' V D'' →
    (* the value restriction on the actual continuation (discharged by [le_tapp_nopred]) *)
    (∀ D2, subtree_at D [1] = Some D2 → TAppNoPred DD C'' C D2) →
    ∃ k mid D1' D2 Ωin' O1' Ω1 Ωo2,
      StepRenOf FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' M'' r'' k ∧ sd_ren sd = sr_ren k ∧
      (∀ l le, C'' !! l = Some le → C !! l = None →
         ∃ L e c, r = ELetLoc (MkLoc L (loc_pos l)) le e ∧ M !! l = None ∧ M'' = <[l := c]> M ∧ loc_atom l ∈ sd_atoms sd) ∧
      D = RNode (MkTLabel (RLet mid) (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 (fill E' r) e2) τ̂ Ωo))) [D1'; D2] ∧
      tconcl D1' = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ωin' (fill E' r) t1 O1') ∧
      tconcl D2 = JExp (MkEJ Θ (MkTyCtx (<[x := t1]> Γ) (Σ ∪ {[lty_loc t1]}) C) Ω1 e2 τ̂ Ωo2) ∧
      AlCtxEq Ωin' Ω ∧ AlCtxEq Ω1 O1' ∧ AlCtxEq Ωo2 Ωo ∧
      let D2w := wk_tree (MkWk ∅ (Σ'' ∪ {[lty_loc t1]}) C'' ∅) (sr_tree k Θ'' D2) in
      TValid DD FD D2w ∧ ClauseComplete D2w ∧
      tconcl D2w = JExp (MkEJ Θ'' (MkTyCtx (<[x := t1]> Γ) (Σ'' ∪ {[lty_loc t1]}) C'') (sr_alctx k Ω1) e2
                           (sr_lty k τ̂) (sr_alctx k Ωo2)) ∧
      (∀ q', W DD D2w q' ↔ ∃ q, q' = sr_pos k q ∧ W DD D2 q) ∧
      (∀ q', W_all DD D2w q' ↔ ∃ q, q' = sr_pos k q ∧ W_all DD D2 q) ∧
      (∀ q', FirstRead DD D2w q' ↔ ∃ q, q' = sr_pos k q ∧ FirstRead DD D2 q) ∧
      (∀ q', MustAgree DD D2w q' ↔ ∃ q, q' = sr_pos k q ∧ MustAgree DD D2 q) ∧
      (∀ p, IsNode D2w p ↔ IsNode D2 p).
  Proof.
    intros Hmeta Hv Hcc Hc Hsb Hg HD1 Hc1 Hpkg Hval.
    pose proof (proj1 Hmeta) as Hstep.
    (* the redex's freshness at the let's six inputs: the renaming fixes Σ and C *)
    destruct (le_let_parts DD FD D Θ Γ Σ C Ω x t1 (fill E' r) e2 τ̂ Ωo Hv Hcc Hc)
      as (mid0 & D10 & D20 & Ωin0 & O10 & Ω10 & Ωo20 & HD & Hv1 & _ & Hc10 & _).
    assert (Hfix : rn_locset (sd_ren sd) Σ = Σ ∧ rn_cenv (sd_ren sd) C = C).
    { apply (sd_ren_fix DD FD _ _ _ _ _ _ _ _ _ sd Σ C Hmeta).
      - intros L ρ le e ->. destruct (le_redex_fresh_atom (DD := DD) (FD := FD) D10 Θ _ Ωin0 E' L ρ le e t1 O10 Hv1 Hc10)
          as (_ & HΣ & HC & _). split; [exact HΣ|exact HC].
      - intros R τ e ->. destruct (le_redex_fresh_region (DD := DD) (FD := FD) D10 Θ _ Ωin0 E' R τ e t1 O10 Hv1 Hc10)
          as (_ & _ & HΣ & HC & _). split; [exact HΣ|exact HC]. }
    destruct Hfix as [HfΣ HfC].
    pose proof (rpa_senv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpkg) as Hsenv.
    pose proof (rpa_cenv_keep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpkg) as Hkeep.
    pose proof (rpa_cenv_new _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpkg) as Hnew.
    pose proof (rpa_local_sets _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpkg) as HlS.
    pose proof (rpa_local_cenv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpkg) as HlC.
    simpl in Hsenv, Hkeep, Hnew, HlS, HlC. rewrite HfΣ in Hsenv, HlS. rewrite HfC in Hkeep, Hnew, HlC.
    destruct (step_meta_fresh DD FD _ _ _ _ _ _ _ _ _ _ Hmeta) as [Hfa Hfr].
    assert (Hbound : ∀ l le, C'' !! l = Some le → C !! l = None →
      ∃ L e c, r = ELetLoc (MkLoc L (loc_pos l)) le e ∧ M !! l = None ∧ M'' = <[l := c]> M ∧ loc_atom l ∈ sd_atoms sd).
    { intros l le H1 H2. exact (step_meta_bound DD FD _ _ _ _ _ _ _ _ _ _ _ _ Hmeta (Hnew l le H1 H2)). }
    destruct (le_carry DD FD Hwf Θ S M Eout x t1 E' r e2 Θ'' S'' M'' r'' Γ Σ C Ω τ̂ Ωo D Lb Rb Σ'' C''
      (sd_atoms sd) (sd_regions sd) Hstep Hv Hcc Hc Hsb Hg Hfa Hfr Hsenv HlS)
      as (k & mid & D1' & D2 & Ωin' & O1' & Ω1 & Ωo2 & Hk & Hrest).
    - apply map_subseteq_spec. intros l le Hl. by apply Hkeep.
    - intros l le H1 H2. destruct (HlC l le H1 H2) as [[Ha HR] Hn].
      destruct (Hbound l le H1 H2) as (_ & _ & _ & _ & _ & _ & Hin). split_and!; [done|done|exact Hn].
    - exact Hval.
    - exists k, mid, D1', D2, Ωin', O1', Ω1, Ωo2. split; [done|]. split; [exact (step_meta_ren DD FD _ _ _ _ _ _ _ _ _ _ _ Hmeta Hk)|].
      split; [exact Hbound|]. exact Hrest.
  Qed.
End carry.
