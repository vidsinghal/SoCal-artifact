(** * The reduct's region names, over the linked step (reduct-names census)

    Every region name of the reduct [r''] of a basic step [r → r''], whose
    metadata [sd] is linked to it ([StepMeta]), is one of:
    - a region name of the redex [r];
    - a region the step freshly introduces ([sd_regions sd]: D-LetRegion's
      [R_f], D-App's supply regions);
    - a name outside the transition footprint (D-Let-Val, D-Case);
    - a region free in the body of the declaration a D-App redex calls.

    The two-disjunct census ([r]'s names or [sd_regions]) is false at a bare
    linked step, for two reasons:
    - D-Let-Val and D-Case contract through [osub]. Its second branch,
      [csub_avoiding] (taken when an atom or region binder of the body is a
      name of a substituted value, [¬ SafeAR]), freshens every binder,
      regions included, at supply names chosen against the footprint; those
      regions are neither [r]'s nor in [lv_sd]'s or [ca_sd]'s empty
      [sd_regions]. They are fresh for the transition, which is what the
      third disjunct records.
    - At D-App, Freshen renames the body's binders to the supply ([sd_regions])
      and [σ] moves the quantified regions to the call's; a region free in
      the body and not quantified stays. Only the declaration's typing
      excludes it (Lean's [BStep.regions_reduct] assumes [FunsOkCC] and keeps a
      declaration-bound disjunct). [body_free_isolated] is that exclusion:
      at a typed declaration a free name of the body is a quantified name
      ([free_static], [fun_inputs_names]), and declaration scope keeps the
      quantified names off the main expression.

    - [step_meta_reduct_regions]: the census at the redex.
    - [fill_reduct_regions]: the same under the package's context [E]
      (the step read at [F_out ∘ E]).
    - [fill_reduct_avoids]: a region of the whole expression, outside
      [E[r]], free in no body of the called declaration, is outside [E[r'']].
    - Helpers: [rn_names_nv] (lexical renaming adds only its targets),
      [vs_names] and [osub_names] ([osub] adds only the substituted values'
      names and names outside its avoidance list). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Store Syntax Results.Syntax Names Results.Names Envs Results.Envs
  Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent Admission Results.Admission Rename Results.Rename
  Prepare Results.Prepare Subst Dynamic Results.Dynamic Results.Subst CASubst Results.CASubst OpSubst Results.OpSubst
  Package AtomMap Results.AtomMap RegionMap Results.RegionMap CallSplit Results.CallSplit Results.CallCensus
  Results.OutputAtoms Results.ScopeTransport Results.CallStage Results.FreshenInv Results.SubstBridge
  Results.ReductScope Results.ReductSingly Results.PendingOut Results.FunBodyFresh Results.CaseReduct
  Results.DAppCensus Results.LSBridge Results.LTBridge Results.LFBridge Results.LABridge Results.LRBridge
  Results.CABridge Results.PreservationLV Results.PreservationDC Results.Rooted Results.DAppPackage Results.LEScope
  Results.LECarry Results.StepMeta.

(** ** Lexical renaming *)

Lemma renof_cases Γ ns n : RenOf Γ ns n → n ∈ ns ∨ n ∈ Γ.*2.
Proof.
  intros (m & Hm & ->). destruct (Results.CallCensus.ren_lookup_cases Γ m) as [Heq|(b & Hb & Heq)]; rewrite Heq;
    [by left|right]. apply elem_of_list_fmap. by exists (m, b).
Qed.

Lemma rn_shadow_sorts ns Γ : RenSorts Γ → RenSorts (shadow ns Γ).
Proof. intros H a b Hab. unfold shadow in Hab. apply elem_of_list_filter in Hab as [_ Hab]. by apply H. Qed.

Lemma loc_names_renpos Γ l n : RenSorts Γ → n ∈ loc_names (MkLoc (loc_atom l) (ren_pos Γ (loc_pos l))) →
  n ∈ loc_names l ∨ n ∈ Γ.*2.
Proof.
  intros HS Hn. apply elem_of_loc_names in Hn as [->| ->]; [left; apply elem_of_loc_names; by left|].
  cbn [loc_pos loc_atom]. unfold ren_pos. cbn [pos_region]. rewrite (Results.CallCensus.ren_region_name Γ _ HS).
  apply renof_cases. exists (NRegion (pos_region (loc_pos l))). split; [apply elem_of_loc_names; by right|done].
Qed.

(** A lexical renaming adds only its targets' names (atoms and regions). *)
Lemma rn_names_nv :
  (∀ e Γ n, RenSorts Γ → sort_of n ≠ 2 → n ∈ expr_names (rn Γ e) → n ∈ expr_names e ∨ n ∈ Γ.*2) ∧
  (∀ p Γ n, RenSorts Γ → sort_of n ≠ 2 → n ∈ pat_names (rn_pat Γ p) → n ∈ pat_names p ∨ n ∈ Γ.*2).
Proof.
  apply (Expr_mutind
    (λ e, ∀ Γ n, RenSorts Γ → sort_of n ≠ 2 → n ∈ expr_names (rn Γ e) → n ∈ expr_names e ∨ n ∈ Γ.*2)
    (λ p, ∀ Γ n, RenSorts Γ → sort_of n ≠ 2 → n ∈ pat_names (rn_pat Γ p) → n ∈ pat_names p ∨ n ∈ Γ.*2));
    cbn [rn rn_pat expr_names pat_names].
  - intros v Γ n HS Hs Hn. exact (renof_cases _ _ _ (Results.CallCensus.ren_val_names Γ v n HS Hn Hs)).
  - intros f locs args Γ n HS Hs Hn. apply elem_of_cons in Hn as [->|Hn]; [by destruct Hs|].
    apply elem_of_app in Hn as [Hn|Hn].
    + destruct (renof_cases _ _ _ (ren_list_names (ren_loc Γ) loc_names Γ locs n
        (λ l n' H _, Results.CallCensus.ren_loc_names Γ l n' HS H) Hn Hs)) as [H|H]; [left; set_solver|by right].
    + destruct (renof_cases _ _ _ (ren_list_names (ren_val Γ) val_names Γ args n
        (λ v n' H Hs', Results.CallCensus.ren_val_names Γ v n' HS H Hs') Hn Hs)) as [H|H]; [left; set_solver|by right].
  - intros K l args Γ n HS Hs Hn. apply elem_of_app in Hn as [Hn|Hn].
    + destruct (renof_cases _ _ _ (Results.CallCensus.ren_loc_names Γ l n HS Hn)) as [H|H]; [left; set_solver|by right].
    + destruct (renof_cases _ _ _ (ren_list_names (ren_val Γ) val_names Γ args n
        (λ v n' H Hs', Results.CallCensus.ren_val_names Γ v n' HS H Hs') Hn Hs)) as [H|H]; [left; set_solver|by right].
  - intros x t e1 e2 IH1 IH2 Γ n HS Hs Hn. apply elem_of_cons in Hn as [->|Hn]; [by destruct Hs|].
    apply elem_of_app in Hn as [Hn|Hn].
    + destruct (renof_cases _ _ _ (Results.CallCensus.ren_lty_names Γ t n HS Hn)) as [H|H]; [left; set_solver|by right].
    + apply elem_of_app in Hn as [Hn|Hn].
      * destruct (IH1 Γ n HS Hs Hn) as [H|H]; [left; set_solver|by right].
      * destruct (IH2 (shadow [NVar x] Γ) n (rn_shadow_sorts _ _ HS) Hs Hn) as [H|H]; [left; set_solver|right].
        exact (shadow_rights _ Γ n H).
  - intros l le e IH Γ n HS Hs Hn. apply elem_of_app in Hn as [Hn|Hn].
    + destruct (loc_names_renpos Γ l n HS Hn) as [H|H]; [left; set_solver|by right].
    + apply elem_of_app in Hn as [Hn|Hn].
      * destruct (renof_cases _ _ _ (Results.CallCensus.ren_le_names Γ le n HS Hn)) as [H|H]; [left; set_solver|by right].
      * destruct (IH _ n (rn_shadow_sorts _ _ HS) Hs Hn) as [H|H]; [left; set_solver|right].
        exact (shadow_rights _ Γ n H).
  - intros R τ e IH Γ n HS Hs Hn. apply elem_of_cons in Hn as [->|Hn]; [left; set_solver|].
    destruct (IH _ n (rn_shadow_sorts _ _ HS) Hs Hn) as [H|H]; [left; set_solver|right].
    exact (shadow_rights _ Γ n H).
  - intros v pats IH Γ n HS Hs Hn. apply elem_of_app in Hn as [Hn|Hn].
    + destruct (renof_cases _ _ _ (Results.CallCensus.ren_val_names Γ v n HS Hn Hs)) as [H|H]; [left; set_solver|by right].
    + apply elem_of_list_join in Hn as (ns & Hn & Hl). apply elem_of_list_In in Hl. rewrite map_map in Hl.
      apply in_map_iff in Hl as (p & <- & Hp). apply elem_of_list_In in Hp.
      rewrite Forall_forall in IH. destruct (IH p Hp Γ n HS Hs Hn) as [H|H]; [left|by right]. apply elem_of_app. right.
      apply elem_of_list_join. exists (pat_names p). split; [done|]. apply elem_of_list_In, in_map, elem_of_list_In. done.
  - intros K bs e IH Γ n HS Hs Hn. apply elem_of_app in Hn as [Hn|Hn].
    + apply elem_of_list_join in Hn as (ns & Hn & Hl). rewrite <-list_fmap_compose in Hl.
      apply elem_of_list_fmap in Hl as (b & -> & Hb). unfold compose, rn_binder in Hn. cbn [fst snd] in Hn.
      apply elem_of_cons in Hn as [->|Hn]; [by destruct Hs|]. unfold lty_names in Hn. cbn [lty_loc] in Hn.
      destruct (loc_names_renpos Γ (lty_loc b.2) n HS Hn) as [H|H]; [left|by right].
      apply elem_of_app. left. apply elem_of_list_join. exists (NVar b.1 :: lty_names b.2). split; [by right|].
      apply elem_of_list_fmap. by exists b.
    + destruct (IH _ n (rn_shadow_sorts _ _ HS) Hs Hn) as [H|H]; [left; set_solver|right].
      exact (shadow_rights _ Γ n H).
Qed.

(** ** [osub] *)

Lemma vval_names r θa Y w n : sort_of n ≠ 2 → n ∈ val_names (vval r θa Y w) → n ∈ val_names w ∨ SubNamed θa n.
Proof.
  intros Hs. destruct w as [z|l]; cbn [vval]; [|by left].
  destruct (θa !! z) as [u|] eqn:E; [intros Hn; right; by exists z, u|].
  case_decide; cbn [val_names]; intros ->%elem_of_list_singleton; by destruct Hs.
Qed.

Lemma vvals_names r θa Y args n : sort_of n ≠ 2 → n ∈ mjoin (val_names <$> (vval r θa Y <$> args)) →
  n ∈ mjoin (val_names <$> args) ∨ SubNamed θa n.
Proof.
  intros Hs Hn. apply elem_of_list_join in Hn as (ns & Hn & Hl). rewrite <-list_fmap_compose in Hl.
  apply elem_of_list_fmap in Hl as (v & -> & Hv). destruct (vval_names r θa Y v n Hs Hn) as [H|H]; [left|by right].
  apply elem_of_list_join. exists (val_names v). split; [done|]. by apply elem_of_list_fmap_1.
Qed.

(** [vrep]'s pass adds only the substituted values' names, atoms and
    regions alike (it renames variables only). *)
Lemma vs_names C r :
  (∀ e θa Y n, sort_of n ≠ 2 → n ∈ expr_names (vs C r θa Y e) → n ∈ expr_names e ∨ SubNamed θa n) ∧
  (∀ p θa Y n, sort_of n ≠ 2 → n ∈ pat_names (vs_pat C r θa Y p) → n ∈ pat_names p ∨ SubNamed θa n).
Proof.
  apply (Expr_mutind
    (λ e, ∀ θa Y n, sort_of n ≠ 2 → n ∈ expr_names (vs C r θa Y e) → n ∈ expr_names e ∨ SubNamed θa n)
    (λ p, ∀ θa Y n, sort_of n ≠ 2 → n ∈ pat_names (vs_pat C r θa Y p) → n ∈ pat_names p ∨ SubNamed θa n));
    cbn [vs vs_pat expr_names pat_names].
  - intros v θa Y n Hs Hn. by apply (vval_names r θa Y).
  - intros f locs args θa Y n Hs Hn. apply elem_of_cons in Hn as [->|Hn]; [by destruct Hs|].
    apply elem_of_app in Hn as [Hn|Hn]; [left; set_solver|].
    destruct (vvals_names r θa Y args n Hs Hn) as [H|H]; [left; set_solver|by right].
  - intros K l args θa Y n Hs Hn. apply elem_of_app in Hn as [Hn|Hn]; [left; set_solver|].
    destruct (vvals_names r θa Y args n Hs Hn) as [H|H]; [left; set_solver|by right].
  - intros z t e1 e2 IH1 IH2 θa Y n Hs Hn. apply elem_of_cons in Hn as [->|Hn]; [by destruct Hs|].
    apply elem_of_app in Hn as [Hn|Hn]; [left; set_solver|]. apply elem_of_app in Hn as [Hn|Hn].
    + destruct (IH1 θa Y n Hs Hn) as [H|H]; [left; set_solver|by right].
    + destruct (IH2 _ _ n Hs Hn) as [H|H]; [left; set_solver|right; by eapply SubNamed_delete].
  - intros l le e IH θa Y n Hs Hn. apply elem_of_app in Hn as [Hn|Hn]; [left; set_solver|].
    apply elem_of_app in Hn as [Hn|Hn]; [left; set_solver|]. destruct (IH θa Y n Hs Hn) as [H|H]; [left; set_solver|by right].
  - intros R τ e IH θa Y n Hs Hn. apply elem_of_cons in Hn as [->|Hn]; [left; set_solver|].
    destruct (IH θa Y n Hs Hn) as [H|H]; [left; set_solver|by right].
  - intros v pats IH θa Y n Hs Hn. apply elem_of_app in Hn as [Hn|Hn].
    + destruct (vval_names r θa Y v n Hs Hn) as [H|H]; [left; set_solver|by right].
    + apply elem_of_list_join in Hn as (ns & Hn & Hl). apply elem_of_list_In in Hl. rewrite map_map in Hl.
      apply in_map_iff in Hl as (p & <- & Hp). apply elem_of_list_In in Hp.
      rewrite Forall_forall in IH. destruct (IH p Hp θa Y n Hs Hn) as [H|H]; [left|by right]. apply elem_of_app. right.
      apply elem_of_list_join. exists (pat_names p). split; [done|]. apply elem_of_list_In, in_map, elem_of_list_In. done.
  - intros K bs e IH θa Y n Hs Hn. apply elem_of_app in Hn as [Hn|Hn].
    + apply elem_of_list_join in Hn as (ns & Hn & Hl). rewrite <-list_fmap_compose in Hl.
      apply elem_of_list_fmap in Hl as (b & -> & Hb). unfold compose in Hn. cbn [fst snd] in Hn.
      apply elem_of_cons in Hn as [->|Hn]; [by destruct Hs|]. left.
      apply elem_of_app. left. apply elem_of_list_join. exists (NVar b.1 :: lty_names b.2). split; [by right|].
      apply elem_of_list_fmap. by exists b.
    + destruct (IH _ _ n Hs Hn) as [H|H]; [left; set_solver|right; by eapply SubNamed_foldr].
Qed.

(** [osub extra θ e]: an atom or region of the result is [e]'s, a
    substituted value's, or a name outside [extra] (the fallback
    branch's freshened binders). *)
Lemma osub_names extra θ e n : sort_of n ≠ 2 → n ∈ expr_names (osub extra θ e) →
  n ∈ expr_names e ∨ SubNamed θ n ∨ n ∉ extra.
Proof.
  intros Hs. unfold osub. destruct (decide (SafeAR θ e)) as [_|_].
  - unfold vrep. intros Hn. destruct (proj1 (vs_names _ _) e θ [] n Hs Hn) as [H|H]; [by left|by right; left].
  - destruct (csub_avoiding_freshen extra θ e) as (e1 & Hfr & ->). intros Hn.
    destruct (proj1 vsub_names e1 θ n Hn) as [H|H]; [|by right; left].
    destruct (freshen_names _ e e1 Hfr n H Hs) as [Hsup|Hfree].
    + right; right. destruct (gen_supply_spec (csub_avoid θ e ++ extra) (expr_binders e)) as (_ & _ & Hav).
      intros Hx. apply (Hav n Hsup). apply elem_of_app. by right.
    + left. by apply (proj1 FreeIn_names).
Qed.

(** ** The declaration's free names *)

(** At a typed declaration, a name free in its body is a quantified name of
    its scheme; declaration scope keeps it off the main expression. *)
Theorem body_free_isolated DD FD Θ e Lb Rb fd Nb ks n :
  SinglyBoundAgainst e FD Lb Rb → fd ∈ FD →
  TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) →
  ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) →
  FreeIn n (fd_body fd) → sort_of n ≠ 2 → n ∉ expr_names e.
Proof.
  intros Hsb Hfd Hv Hcc Hfree Hs.
  destruct (proj1 (elem_of_list_lookup _ _) Hfd) as (i & Hi).
  pose proof Hv as Hv'. apply adequacy_FunDef in Hv' as (Hr & _). destruct Hr as (Hsf & _).
  destruct (fun_body_pending_empty Θ fd Nb ks Hv Hcc (sb_body_atoms _ _ _ _ Hsb i fd Hi))
    as (_ & k & _ & Hvk & Hcck & A0 & N0 & Oc & Hc & HA0 & HN0 & _).
  assert (Hsd : ScopeDisc (fd_body fd)) by exact (SinglyBound_ScopeDisc_body e FD Lb Rb i fd Hsb Hi).
  pose proof (free_static (DD := DD) (FD := FD) k Hvk Hcck) as HFS. rewrite Hc in HFS. simpl in HFS.
  pose proof (fun_inputs_names DD Θ fd A0 N0 Hsf HA0 HN0 n (HFS Hsd n Hfree Hs) Hs) as (q & Hq & Hqn).
  destruct Hsb as (_ & _ & _ & Hd). destruct (proj1 (Hd i fd Hi) n) as [Hiso _]; [|exact Hiso].
  unfold quant_names. apply elem_of_app. destruct Hqn as [->| ->]; [left|right]; apply elem_of_list_fmap;
    [exists q.1|exists q.2]; (split; [done|]); apply elem_of_list_fmap; by exists q.
Qed.

(** ** The census *)

Section census.
  Context (DD : Decls) (FD : list FunDecl).

  Lemma reg_name_sort R : sort_of (NRegion R) ≠ 2.
  Proof. done. Qed.

  (** An atom-only renaming target is no region. *)
  Lemma atom_rename_regions L Lf e R : NRegion R ∈ expr_names (atom_rename L Lf e) → NRegion R ∈ expr_names e.
  Proof.
    intros Hn. assert (HS : RenSorts [(NAtom L, NAtom Lf)]).
    { intros a b Hab. apply elem_of_list_singleton in Hab. by injection Hab as -> ->. }
    destruct (proj1 rn_names_nv e _ _ HS (reg_name_sort R) Hn) as [H|H]; [done|]. simpl in H. set_solver.
  Qed.

  Lemma region_rename_regions R0 Rf e R : NRegion R ∈ expr_names (region_rename R0 Rf e) →
    NRegion R ∈ expr_names e ∨ R = Rf.
  Proof.
    intros Hn. assert (HS : RenSorts [(NRegion R0, NRegion Rf)]).
    { intros a b Hab. apply elem_of_list_singleton in Hab. by injection Hab as -> ->. }
    destruct (proj1 rn_names_nv e _ _ HS (reg_name_sort R) Hn) as [H|H]; [by left|right]. simpl in H.
    apply elem_of_list_singleton in H. by injection H.
  Qed.

  Lemma case_ren_regions bs Lfs e R : NRegion R ∈ expr_names (rn (case_ren bs Lfs) e) → NRegion R ∈ expr_names e.
  Proof.
    intros Hn. assert (HS : RenSorts (case_ren bs Lfs)).
    { intros a b Hab. unfold case_ren in Hab. apply elem_of_zip_l in Hab as Ha. apply elem_of_zip_r in Hab as Hb.
      apply elem_of_list_fmap in Ha as (a0 & -> & _). apply elem_of_list_fmap in Hb as (b0 & -> & _). done. }
    destruct (proj1 rn_names_nv e _ _ HS (reg_name_sort R) Hn) as [H|H]; [done|exfalso].
    apply elem_of_list_fmap in H as ([a b] & Heq & Hab). simpl in Heq. subst b. unfold case_ren in Hab.
    apply elem_of_zip_r in Hab. apply elem_of_list_fmap in Hab as (b0 & Hb & _). discriminate.
  Qed.

  (** The census at the redex. *)
  Theorem step_meta_reduct_regions Θ S M E r Θ' S' M' r'' sd R :
    StepMeta DD FD Θ S M E r Θ' S' M' r'' sd →
    NRegion R ∈ expr_names r'' →
    NRegion R ∈ expr_names r ∨ R ∈ sd_regions sd ∨ NRegion R ∉ footprint FD Θ S M E r ∨
    ∃ fn locs vs ts xs ef, r = EApp fn locs vs ∧ FunctionLookup FD fn ts xs ef ∧ FreeIn (NRegion R) ef.
  Proof.
    intros [Hst H] HR.
    destruct H as [H|[H|[H|[H|[H|[H|[H|[[H (Lfs & -> & HP)]|H]]]]]]]].
    - (* D-Let-Val *)
      destruct H as (x & t1 & v & e2 & -> & -> & ->).
      destruct (osub_names _ _ _ _ (reg_name_sort R) HR) as [H|[(z & w & Hz & Hw)|H]].
      + left. simpl. set_solver.
      + left. apply lookup_singleton_Some in Hz as [_ <-]. simpl. set_solver.
      + by right; right; left.
    - (* D-LetRegion *)
      destruct H as (R0 & τ & e & Rf & -> & _ & _ & -> & ->).
      destruct (region_rename_regions R0 Rf e R HR) as [H| ->]; [left; simpl; set_solver|right; left; simpl; set_solver].
    - (* D-LetLoc-Start *)
      destruct H as (L & R0 & τ & e & Lf & c & -> & _ & _ & -> & ->). left. simpl.
      apply atom_rename_regions in HR. set_solver.
    - (* D-LetLoc-Advance-Tags *)
      destruct H as (L & ρ & L' & K & e & Lf & c & -> & _ & _ & -> & ->). left. simpl.
      apply atom_rename_regions in HR. set_solver.
    - (* D-LetLoc-Advance-Field *)
      destruct H as (L & ρ & L' & K & j & t0 & e & Lf & c & g & -> & _ & _ & -> & ->). left. simpl.
      apply atom_rename_regions in HR. set_solver.
    - (* D-LetLoc-After *)
      destruct H as (L & ρ & L' & τ' & e & Lf & c' & -> & _ & _ & -> & ->). left. simpl.
      apply atom_rename_regions in HR. set_solver.
    - (* D-DataConstructor *)
      destruct H as (K & l & vs & i & CF & -> & _ & -> & _ & ->). left. simpl in HR |- *. set_solver.
    - (* D-Case *)
      destruct H as (ls & pats & i & CF & τ & τs & κ & K & bs & eκ & m & Lfs0 & θ & -> & _ & _ & _ & _ & Hκ & _ & _ &
        Hθ & -> & [=]). subst Lfs0.
      destruct (osub_names _ _ _ _ (reg_name_sort R) HR) as [H|[H|H]].
      + left. apply (pat_names_case _ _ κ (PClause K bs eκ)); [done|]. cbn [pat_names]. apply elem_of_app. right.
        by apply case_ren_regions in H.
      + left. destruct (case_subnamed _ _ _ _ _ _ _ _ Hθ H) as [(L & _ & Heq)|Heq]; [discriminate|].
        injection Heq as ->. cbn [expr_names val_names]. apply elem_of_app. left. apply elem_of_loc_names. by right.
      + right; right; left. intros Hf. apply H. apply elem_of_app. by left.
    - (* D-App *)
      destruct H as (fn & locs & vs & ts & xs & ef & lout & -> & Hfl & _ & ->).
      destruct (inv_app _ _ _ _ _ _ _ _ _ _ _ Hst)
        as (ts1 & xs1 & e1 & q1 & a1 & r1 & sup & e1' & θ1 & Hfl1 & _ & _ & _ & _ & _ & _ & _ & Hpk & Hfr & Hθ & _ & _ & _ & Hr').
      assert (Hb : expr_binders r'' = sup) by (rewrite Hr'; by eapply dapp_reduct_binders).
      rewrite Hr' in HR. destruct (proj1 vsub_names _ θ1 _ HR) as [H|H].
      + rewrite (proj1 (lm_expr_ls _)) in H.
        destruct (proj1 (lm_names (ls_loc (dapp_sigma ts1 locs)) _ (ls_loc_names (dapp_sigma ts1 locs))) e1' _ H)
          as [H1|H1].
        * destruct (freshen_names sup e1 e1' Hfr _ H1 (reg_name_sort R)) as [Hs|Hf].
          -- right; left. cbn [sd_regions dapp_sd]. apply elem_of_regions_of. by rewrite Hb.
          -- right; right; right. by exists fn, locs, vs, ts1, xs1, e1.
        * left. cbn [expr_names]. cbn [ls_targets dapp_sigma] in H1. set_solver.
      + left. pose proof (vsub_SubNamed_args xs1 vs θ1 _ Hθ H). cbn [expr_names]. set_solver.
  Qed.

  (** The census under the package's context. *)
  Corollary fill_reduct_regions Θ S M Fout E r Θ' S' M' r'' sd R :
    StepMeta DD FD Θ S M (ctx_comp Fout E) r Θ' S' M' r'' sd →
    NRegion R ∈ expr_names (fill E r'') →
    NRegion R ∈ expr_names (fill E r) ∨ R ∈ sd_regions sd ∨ NRegion R ∉ footprint FD Θ S M (ctx_comp Fout E) r ∨
    ∃ fn locs vs ts xs ef, r = EApp fn locs vs ∧ FunctionLookup FD fn ts xs ef ∧ FreeIn (NRegion R) ef.
  Proof.
    intros Hm HR. destruct (fill_names_inv E r'' r _ HR) as [H|H]; [by left|].
    destruct (step_meta_reduct_regions _ _ _ _ _ _ _ _ _ _ R Hm H) as [H1|H1]; [left; by apply expr_names_fill|by right].
  Qed.

  (** A region of the whole expression outside [E[r]], free in no body of
      the called declaration, is outside [E[r'']]. *)
  Corollary fill_reduct_avoids Θ S M Fout E r Θ' S' M' r'' sd R :
    StepMeta DD FD Θ S M (ctx_comp Fout E) r Θ' S' M' r'' sd →
    NRegion R ∈ expr_names (fill (ctx_comp Fout E) r) → NRegion R ∉ expr_names (fill E r) →
    (∀ fn locs vs ts xs ef, r = EApp fn locs vs → FunctionLookup FD fn ts xs ef → ¬ FreeIn (NRegion R) ef) →
    NRegion R ∉ expr_names (fill E r'').
  Proof.
    intros Hm Hw Hout Hfd HR. pose proof (step_meta_fresh DD FD _ _ _ _ _ _ _ _ _ _ Hm) as [_ Hfr].
    assert (Htr : NRegion R ∈ transition_names S M (fill (ctx_comp Fout E) r) FD).
    { unfold transition_names. set_solver. }
    destruct (fill_reduct_regions _ _ _ _ _ _ _ _ _ _ _ R Hm HR) as [H|[H|[H|(fn & locs & vs & ts & xs & ef & Hr & Hl & Hf)]]].
    - done.
    - destruct (Hfr R H) as [Hfresh _]. by apply Hfresh.
    - apply H. unfold footprint. apply elem_of_app. by left.
    - exact (Hfd fn locs vs ts xs ef Hr Hl Hf).
  Qed.
End census.
