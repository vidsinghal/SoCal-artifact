(** * lem:preservation-le: rp:singly of the rebuilt [let]

    Item rp:singly of def:reduct-package for the rebuilt T-Let of
    [le_rebuild]: the reduct [let x : t₁ = e₁'' in e₂] satisfies
    def:singlybound's global binder uniqueness and scope discipline
    against the configuration's declarations and bootstrap — the
    [SinglyBoundAgainst] conjunct [ReductPackageAt] asks at the outer
    reduct [e'' = let x : t₁ = e₁'' in e₂]. It is proved, not assumed.

    ** Route

    The inner package's rp:singly gives [e₁'' = E'[r'']] singly bound; the
    actual T-Let's [ph_sb] gives [let x : t₁ = E'[r] in e₂] singly bound.
    [SinglyBound_let_reduct] (Lean [SinglyBound.le_reduct]) combines them
    under two census premises: every atom or region binder of [e₁''] is a
    binder of [e₁ = E'[r]] or absent from the old [let]; every atom or
    region of [e₁''] is a name of [e₁] or absent from the old [let]. Then:
    - uniqueness: [e₁'']'s binders against [e₂]'s ([NoDup_app3]): an old
      binder of [e₁] is not one of [e₂]'s (the old uniqueness); an absent
      one is not, since [e₂]'s binders occur in the old [let];
    - scope ([ScopeDisc] of the new [let], hence [MainScope]): a binder
      of [e₁''] occurs neither in the annotation [t₁] nor in [e₂] (old
      binder: the old scope; absent: absent); a binder of [e₂] occurs
      neither in [t₁] (old scope) nor in [e₁''] (an [e₁''] name is an [e₁]
      name, excluded by the old scope, or absent from the old [let], which
      contains [e₂]'s binders). The [let]'s variable [x] is no atom or
      region and is not a site;
    - declaration scope: a declaration's isolated name is absent from the
      old [let] (old declaration scope) and from [e₁''] (inner declaration
      scope), hence from the new [let]. No census is needed here.

    The census premises are discharged at the actual step ([le_singly]),
    read at its context [E = E_out ∘ (let x = E' in e₂)]:
    - [step_meta_reduct_binders] (Lean [BStep.ab_reduct]/[rb_reduct]): an
      atom or region binder of the reduct [r''] is a binder of [r], a
      member of [sd_atoms]/[sd_regions], or outside the transition
      footprint — the last at D-Let-Val and D-Case, whose [osub] fallback
      ([csub_avoiding]) renames binders to supply names chosen against the
      footprint ([osub_binders_fresh]); the lexical renamings keep binders
      ([rn_binders_calls]); D-App's binders are its supply, which is its
      [sd] lists.
    - [step_meta_reduct_names] (Lean [BStep.atoms_reduct]/[regions_reduct];
      the sort-generic form of [step_meta_reduct_regions]):
      an atom or region of [r''] is a name of [r], a member of
      [sd_atoms]/[sd_regions], outside the footprint, or — at D-App — free
      in the called declaration's body. It is not claimed that every
      reduct name is an old redex name or a supply pick.
    - The [sd] picks are fresh for the transition ([step_meta_fresh]), and
      the footprint contains the whole expression
      [E_out[let x : t₁ = E'[r] in e₂]]; so both are absent from the old
      [let] ([step_meta_new_out]).
    - The called body's free names: by the call-site typing premise of
      [le_rebuild] and [ph_sb], [body_free_isolated] keeps them off the old
      [let].

    ** Lean correspondence

    [le_singly] is Lean's [le_singly] (LESingly.lean), which
    [lem_preservation_le_package_of] uses to discharge [le_package_core]'s
    [hsingly]. Lean assumes [FunsOkCC DD FD Θ] (every declaration typed,
    clause-complete) for the called-body disjunct of [BStep.atoms_reduct]
    /[regions_reduct] and keeps a declaration-bound disjunct; here the
    premise is [le_rebuild]'s call-site typing [Hfun] (only the called
    declaration, only at a call), and the disjunct is the body's free
    names ([body_free_isolated]: a typed body's free names are quantified
    names, isolated by declaration scope). Lean's [BStep] has no
    capture-avoiding fallback, so its binder census has no footprint
    disjunct; Rocq's [osub] does, and the footprint disjunct carries it.

    ** Exports

    - [step_meta_reduct_names], [step_meta_reduct_binders]: the censuses
      over [StepMeta], all nine step forms.
    - [step_meta_new_out]: the new names are absent from [E[r]].
    - [SinglyBound_let_reduct]: the syntactic combination.
    - [le_singly] (rp:singly) and [le_cross_boundary] (its cross-boundary
      consequences), under exactly [le_rebuild]'s premises (section style
      of [LEOuterStatic.v], forced by [Proof using]).

    Constructive throughout; no new axiom. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Store Syntax Results.Syntax Names Results.Names Envs Results.Envs
  Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent Admission Results.Admission Rename Results.Rename
  Prepare Results.Prepare Subst Dynamic Results.Dynamic Results.Subst CASubst Results.CASubst OpSubst Results.OpSubst
  Package AtomMap Results.AtomMap RegionMap Results.RegionMap CallSplit Results.CallSplit Results.CallCensus
  Results.OutputAtoms Results.ScopeTransport Results.CallStage Results.FreshenInv Results.SubstBridge
  Results.ReductScope Results.ReductSingly Results.PendingOut Results.FunBodyFresh Results.CaseReduct
  Results.DAppCensus Results.LSBridge Results.LTBridge Results.LFBridge Results.LABridge Results.LRBridge
  Results.CABridge Results.PreservationLV Results.PreservationDC Results.Rooted Results.DAppPackage Results.LEScope
  Results.LECarry Results.StepMeta Results.ReductNames
  Traces StoreWF Results.StoreWF Alloc Effects KeyImage Results.KeyImage Results.RegionEquiv Resolve
  Results.CallTransport Results.ApRooted Results.PreservationAP Results.Restriction Results.InertRestore
  Results.InertWeaken Results.BinderScope Results.Descent Results.Inversion Results.AllocDomain Results.Effects
  Results.Alloc Results.TraceDom Results.Transport Results.Weaken Results.CfgClause Results.TransportDefs
  Results.WorldWeaken Results.LRCensus Results.PackageFocus Results.LERemoval Results.LELinked Results.LEWeaken
  Results.LEValue Results.LERestore Results.LEReconcile Results.LEKeyRestrict Results.CallCone Results.TraceMap
  Results.TraceChain Results.LEInterface Results.LERestoreWF Results.LERebuild.

(** ** 1. Binders under a context *)

Lemma fill_binders_inv E e e' n : n ∈ expr_binders (fill E e) → n ∈ expr_binders (fill E e') ∨ n ∈ expr_binders e.
Proof.
  induction E as [|x t E IH e2]; cbn [fill expr_binders]; [by right|].
  intros [->|Hn]%elem_of_cons; [left; by left|].
  apply elem_of_app in Hn as [Hn|Hn].
  - destruct (IH Hn) as [H|H]; [left; right; set_solver|by right].
  - left. right. set_solver.
Qed.

Lemma atoms_of_var z l : atoms_of (NVar z :: l) = atoms_of l.
Proof. done. Qed.

Lemma regions_of_var z l : regions_of (NVar z :: l) = regions_of l.
Proof. done. Qed.

Lemma NoDup_app3 {A} (l1 l2 l3 : list A) : NoDup (l1 ++ l3) → NoDup (l2 ++ l3) → (∀ a, a ∈ l1 → a ∉ l2) →
  NoDup (l1 ++ l2 ++ l3).
Proof.
  intros (Hn1 & H13 & Hn3)%NoDup_app (Hn2 & H23 & _)%NoDup_app Hd.
  apply NoDup_app. split_and!; [exact Hn1| |apply NoDup_app; split_and!; [exact Hn2|exact H23|exact Hn3]].
  intros a Ha Hb. apply elem_of_app in Hb as [Hb|Hb]; [exact (Hd a Ha Hb)|exact (H13 a Ha Hb)].
Qed.

(** ** 2. The reduct's names and binders, over the linked step *)

Section census.
  Context (DD : Decls) (FD : list FunDecl).

  Lemma atom_rename_names L Lf e n : sort_of n ≠ 2 → n ∈ expr_names (atom_rename L Lf e) →
    n ∈ expr_names e ∨ n = NAtom Lf.
  Proof.
    intros Hs Hn. assert (HS : RenSorts [(NAtom L, NAtom Lf)]).
    { intros a b Hab. apply elem_of_list_singleton in Hab. by injection Hab as -> ->. }
    destruct (proj1 rn_names_nv e _ _ HS Hs Hn) as [H|H]; [by left|right]. simpl in H.
    by apply elem_of_list_singleton in H.
  Qed.

  Lemma region_rename_names R0 Rf e n : sort_of n ≠ 2 → n ∈ expr_names (region_rename R0 Rf e) →
    n ∈ expr_names e ∨ n = NRegion Rf.
  Proof.
    intros Hs Hn. assert (HS : RenSorts [(NRegion R0, NRegion Rf)]).
    { intros a b Hab. apply elem_of_list_singleton in Hab. by injection Hab as -> ->. }
    destruct (proj1 rn_names_nv e _ _ HS Hs Hn) as [H|H]; [by left|right]. simpl in H.
    by apply elem_of_list_singleton in H.
  Qed.

  Lemma case_ren_names bs Lfs e n : sort_of n ≠ 2 → n ∈ expr_names (rn (case_ren bs Lfs) e) →
    n ∈ expr_names e ∨ ∃ L, n = NAtom L ∧ L ∈ Lfs.
  Proof.
    intros Hs Hn. assert (HS : RenSorts (case_ren bs Lfs)).
    { intros a b Hab. unfold case_ren in Hab. apply elem_of_zip_l in Hab as Ha. apply elem_of_zip_r in Hab as Hb.
      apply elem_of_list_fmap in Ha as (a0 & -> & _). apply elem_of_list_fmap in Hb as (b0 & -> & _). done. }
    destruct (proj1 rn_names_nv e _ _ HS Hs Hn) as [H|H]; [by left|right]. exact (case_ren_rights bs Lfs n H).
  Qed.

  (** The name census at the redex: every atom or region of the reduct. *)
  Theorem step_meta_reduct_names Θ S M E r Θ' S' M' r'' sd n :
    StepMeta DD FD Θ S M E r Θ' S' M' r'' sd → sort_of n ≠ 2 → n ∈ expr_names r'' →
    n ∈ expr_names r ∨ (∃ a, n = NAtom a ∧ a ∈ sd_atoms sd) ∨ (∃ R, n = NRegion R ∧ R ∈ sd_regions sd) ∨
    n ∉ footprint FD Θ S M E r ∨
    ∃ fn locs vs ts xs ef, r = EApp fn locs vs ∧ FunctionLookup FD fn ts xs ef ∧ FreeIn n ef.
  Proof.
    intros [Hst H] Hs Hn.
    destruct H as [H|[H|[H|[H|[H|[H|[H|[[H (Lfs & -> & HP)]|H]]]]]]]].
    - (* D-Let-Val *)
      destruct H as (x & t1 & v & e2 & -> & -> & ->).
      destruct (osub_names _ _ _ _ Hs Hn) as [H|[(z & w & Hz & Hw)|H]].
      + left. simpl. set_solver.
      + left. apply lookup_singleton_Some in Hz as [_ <-]. simpl. set_solver.
      + by right; right; right; left.
    - (* D-LetRegion *)
      destruct H as (R0 & τ & e & Rf & -> & _ & _ & -> & ->).
      destruct (region_rename_names R0 Rf e n Hs Hn) as [H| ->]; [left; simpl; set_solver|].
      right; right; left. exists Rf. split; [done|]. cbn [sd_regions lr_sd]. by apply elem_of_list_singleton.
    - (* D-LetLoc-Start *)
      destruct H as (L & R0 & τ & e & Lf & c & -> & _ & _ & -> & ->).
      destruct (atom_rename_names L Lf e n Hs Hn) as [H| ->]; [left; simpl; set_solver|].
      right; left. exists Lf. split; [done|]. cbn [sd_atoms ls_sd]. by apply elem_of_list_singleton.
    - (* D-LetLoc-Advance-Tags *)
      destruct H as (L & ρ & L' & K & e & Lf & c & -> & _ & _ & -> & ->).
      destruct (atom_rename_names L Lf e n Hs Hn) as [H| ->]; [left; simpl; set_solver|].
      right; left. exists Lf. split; [done|]. cbn [sd_atoms lt_sd]. by apply elem_of_list_singleton.
    - (* D-LetLoc-Advance-Field *)
      destruct H as (L & ρ & L' & K & j & t0 & e & Lf & c & g & -> & _ & _ & -> & ->).
      destruct (atom_rename_names L Lf e n Hs Hn) as [H| ->]; [left; simpl; set_solver|].
      right; left. exists Lf. split; [done|]. cbn [sd_atoms lf_sd]. by apply elem_of_list_singleton.
    - (* D-LetLoc-After *)
      destruct H as (L & ρ & L' & τ' & e & Lf & c' & -> & _ & _ & -> & ->).
      destruct (atom_rename_names L Lf e n Hs Hn) as [H| ->]; [left; simpl; set_solver|].
      right; left. exists Lf. split; [done|]. cbn [sd_atoms la_sd]. by apply elem_of_list_singleton.
    - (* D-DataConstructor *)
      destruct H as (K & l & vs & i & CF & -> & _ & -> & _ & ->). left. simpl in Hn |- *. set_solver.
    - (* D-Case *)
      destruct H as (ls & pats & i & CF & τ & τs & κ & K & bs & eκ & m & Lfs0 & θ & -> & _ & _ & _ & _ & Hκ & _ & _ &
        Hθ & -> & [=]). subst Lfs0.
      destruct (osub_names _ _ _ _ Hs Hn) as [H|[H|H]].
      + destruct (case_ren_names bs Lfs eκ n Hs H) as [H'|(L & -> & HL)].
        * left. apply (pat_names_case _ _ κ (PClause K bs eκ)); [done|]. cbn [pat_names]. apply elem_of_app. by right.
        * right; left. exists L. split; [done|exact HL].
      + destruct (case_subnamed _ _ _ _ _ _ _ _ Hθ H) as [(L & HL & ->)| ->].
        * right; left. exists L. split; [done|exact HL].
        * left. cbn [expr_names val_names]. apply elem_of_app. left. apply elem_of_loc_names. by right.
      + right; right; right; left. intros Hf. apply H. apply elem_of_app. by left.
    - (* D-App *)
      destruct H as (fn & locs & vs & ts & xs & ef & lout & -> & Hfl & _ & ->).
      destruct (inv_app _ _ _ _ _ _ _ _ _ _ _ Hst)
        as (ts1 & xs1 & e1 & q1 & a1 & r1 & sup & e1' & θ1 & Hfl1 & _ & _ & _ & _ & _ & _ & _ & Hpk & Hfr & Hθ & _ & _ & _ & Hr').
      assert (Hb : expr_binders r'' = sup) by (rewrite Hr'; by eapply dapp_reduct_binders).
      rewrite Hr' in Hn. destruct (proj1 vsub_names _ θ1 _ Hn) as [H|H].
      + rewrite (proj1 (lm_expr_ls _)) in H.
        destruct (proj1 (lm_names (ls_loc (dapp_sigma ts1 locs)) _ (ls_loc_names (dapp_sigma ts1 locs))) e1' _ H)
          as [H1|H1].
        * destruct (freshen_names sup e1 e1' Hfr _ H1 Hs) as [Hsup|Hf].
          -- right. rewrite <-Hb in Hsup. destruct n as [a|R|z].
             ++ left. exists a. split; [done|]. cbn [sd_atoms dapp_sd]. by apply elem_of_atoms_of.
             ++ right; left. exists R. split; [done|]. cbn [sd_regions dapp_sd]. by apply elem_of_regions_of.
             ++ by destruct Hs.
          -- right; right; right; right. by exists fn, locs, vs, ts1, xs1, e1.
        * left. cbn [expr_names]. cbn [ls_targets dapp_sigma] in H1. set_solver.
      + left. pose proof (vsub_SubNamed_args xs1 vs θ1 _ Hθ H). cbn [expr_names]. set_solver.
  Qed.

  (** The binder census at the redex: every atom or region binder of the
      reduct. *)
  Theorem step_meta_reduct_binders Θ S M E r Θ' S' M' r'' sd n :
    StepMeta DD FD Θ S M E r Θ' S' M' r'' sd → sort_of n ≠ 2 → n ∈ expr_binders r'' →
    n ∈ expr_binders r ∨ (∃ a, n = NAtom a ∧ a ∈ sd_atoms sd) ∨ (∃ R, n = NRegion R ∧ R ∈ sd_regions sd) ∨
    n ∉ footprint FD Θ S M E r.
  Proof.
    intros [Hst H] Hs Hn.
    destruct H as [H|[H|[H|[H|[H|[H|[H|[[H (Lfs & -> & HP)]|H]]]]]]]].
    - (* D-Let-Val: [osub] keeps the body's binders or picks new ones off the footprint *)
      destruct H as (x & t1 & v & e2 & -> & -> & ->).
      destruct (osub_binders_fresh _ _ _ n Hn) as [H|[H _]]; [left; simpl; set_solver|by right; right; right].
    - (* D-LetRegion *)
      destruct H as (R0 & τ & e & Rf & -> & _ & _ & -> & ->).
      unfold region_rename in Hn. rewrite (proj1 (proj1 rn_binders_calls _ _)) in Hn. left. simpl. by right.
    - destruct H as (L & R0 & τ & e & Lf & c & -> & _ & _ & -> & ->).
      unfold atom_rename in Hn. rewrite (proj1 (proj1 rn_binders_calls _ _)) in Hn. left. simpl. by right.
    - destruct H as (L & ρ & L' & K & e & Lf & c & -> & _ & _ & -> & ->).
      unfold atom_rename in Hn. rewrite (proj1 (proj1 rn_binders_calls _ _)) in Hn. left. simpl. by right.
    - destruct H as (L & ρ & L' & K & j & t0 & e & Lf & c & g & -> & _ & _ & -> & ->).
      unfold atom_rename in Hn. rewrite (proj1 (proj1 rn_binders_calls _ _)) in Hn. left. simpl. by right.
    - destruct H as (L & ρ & L' & τ' & e & Lf & c' & -> & _ & _ & -> & ->).
      unfold atom_rename in Hn. rewrite (proj1 (proj1 rn_binders_calls _ _)) in Hn. left. simpl. by right.
    - (* D-DataConstructor: a value *)
      destruct H as (K & l & vs & i & CF & -> & _ & -> & _ & ->). simpl in Hn. by apply elem_of_nil in Hn.
    - (* D-Case: the selected clause's body binders, or [osub]'s picks off the footprint *)
      destruct H as (ls & pats & i & CF & τ & τs & κ & K & bs & eκ & m & Lfs0 & θ & -> & _ & _ & _ & _ & Hκ & _ & _ &
        Hθ & -> & [=]). subst Lfs0.
      destruct (osub_binders_fresh _ _ _ n Hn) as [H|[H _]].
      + left. rewrite (proj1 (proj1 rn_binders_calls _ _)) in H. cbn [expr_binders].
        apply (mjoin_map_elem _ _ _ (PClause K bs eκ)); [by eapply elem_of_list_lookup_2|].
        cbn [pat_binders_names]. apply elem_of_app. by right.
      + right; right; right. intros Hf. apply H. apply elem_of_app. by left.
    - (* D-App: the reduct's binders are the step's supply, its [sd] lists *)
      destruct H as (fn & locs & vs & ts & xs & ef & lout & -> & Hfl & _ & ->). right. destruct n as [a|R|z].
      + left. exists a. split; [done|]. cbn [sd_atoms dapp_sd]. by apply elem_of_atoms_of.
      + right; left. exists R. split; [done|]. cbn [sd_regions dapp_sd]. by apply elem_of_regions_of.
      + by destruct Hs.
  Qed.

  (** A freshened name, or one outside the footprint, is absent from the
      whole expression [E[r]]. *)
  Lemma step_meta_new_out Θ S M E r Θ' S' M' r'' sd n :
    StepMeta DD FD Θ S M E r Θ' S' M' r'' sd →
    (∃ a, n = NAtom a ∧ a ∈ sd_atoms sd) ∨ (∃ R, n = NRegion R ∧ R ∈ sd_regions sd) ∨ n ∉ footprint FD Θ S M E r →
    n ∉ expr_names (fill E r).
  Proof.
    intros Hm Hn Hin. destruct (step_meta_fresh DD FD _ _ _ _ _ _ _ _ _ _ Hm) as [Ha Hr].
    destruct Hn as [(a & -> & Ha')|[(R & -> & HR')|Hn]].
    - destruct (Ha a Ha') as [Hf _]. apply Hf. unfold transition_names. set_solver.
    - destruct (Hr R HR') as [Hf _]. apply Hf. unfold transition_names. set_solver.
    - apply Hn. unfold footprint, transition_names. set_solver.
  Qed.
End census.

(** ** 3. Uniqueness and scope at a reassembled [let] *)

(** Lean [SinglyBound.le_reduct]. *)
Theorem SinglyBound_let_reduct x t e1 e1'' e2 FD Lb Rb :
  SinglyBoundAgainst (ELet x t e1 e2) FD Lb Rb → SinglyBoundAgainst e1'' FD Lb Rb →
  (∀ n, n ∈ expr_binders e1'' → sort_of n ≠ 2 → n ∈ expr_binders e1 ∨ n ∉ expr_names (ELet x t e1 e2)) →
  (∀ n, n ∈ expr_names e1'' → sort_of n ≠ 2 → n ∈ expr_names e1 ∨ n ∉ expr_names (ELet x t e1 e2)) →
  SinglyBoundAgainst (ELet x t e1'' e2) FD Lb Rb.
Proof.
  intros Hsb Hsb1 hab hat.
  pose proof (SinglyBound_ScopeDisc_main _ _ _ _ Hsb) as Hsd. cbn [ScopeDisc] in Hsd.
  destruct Hsd as (_ & Hsd2 & H12 & H21).
  pose proof (SinglyBound_ScopeDisc_main _ _ _ _ Hsb1) as Hsd1.
  destruct Hsb as (Ha & Hr & _ & Hd). destruct Hsb1 as (Ha1 & Hr1 & _ & Hd1).
  (* a binder of [e₂] occurs in the old [let] *)
  assert (H2in : ∀ n, n ∈ expr_binders e2 → n ∈ expr_names (ELet x t e1 e2)).
  { intros n Hn. pose proof (expr_binders_names e2 n Hn). cbn [expr_names]. set_solver. }
  split_and!.
  - (* atom binders *)
    unfold sb_atoms in Ha, Ha1 |- *. cbn [expr_binders] in Ha |- *.
    rewrite atoms_of_var, atoms_of_app, <-app_assoc in Ha. rewrite atoms_of_var, atoms_of_app, <-app_assoc.
    apply NoDup_app in Ha as (_ & Hd12 & Hn2).
    apply NoDup_app3; [exact Ha1|exact Hn2|].
    intros a Ha1' Ha2. apply elem_of_atoms_of in Ha1'. destruct (hab _ Ha1' ltac:(done)) as [Hb|Hout].
    + apply (Hd12 a); [by apply elem_of_atoms_of|]. apply elem_of_app. by left.
    + apply Hout, H2in. by apply elem_of_atoms_of.
  - (* region binders *)
    unfold sb_regions in Hr, Hr1 |- *. cbn [expr_binders] in Hr |- *.
    rewrite regions_of_var, regions_of_app, <-app_assoc in Hr. rewrite regions_of_var, regions_of_app, <-app_assoc.
    apply NoDup_app in Hr as (_ & Hd12 & Hn2).
    apply NoDup_app3; [exact Hr1|exact Hn2|].
    intros R HR1 HR2. apply elem_of_regions_of in HR1. destruct (hab _ HR1 ltac:(done)) as [Hb|Hout].
    + apply (Hd12 R); [by apply elem_of_regions_of|]. apply elem_of_app. by left.
    + apply Hout, H2in. by apply elem_of_regions_of.
  - (* main-expression scope, through [ScopeDisc] *)
    apply ScopeDisc_MainScope_main. cbn [ScopeDisc]. split_and!.
    + exact Hsd1.
    + exact Hsd2.
    + intros n Hn. apply elem_of_ar in Hn as [Hn Hs]. destruct (hab n Hn Hs) as [Hb|Hout].
      * apply H12. by apply elem_of_ar.
      * split; intros Hm; apply Hout; cbn [expr_names]; set_solver.
    + intros n Hn. destruct (H21 n Hn) as [Ht He1]. split; [done|].
      apply elem_of_ar in Hn as [Hn Hs]. intros Hm. destruct (hat n Hm Hs) as [H1|Hout]; [done|].
      by apply Hout, H2in.
  - (* declaration scope: isolated off the old [let] and off [e₁''] *)
    intros i fd Hi. destruct (Hd i fd Hi) as [Hq Hb]. destruct (Hd1 i fd Hi) as [Hq1 Hb1].
    assert (Hiso : ∀ n, Isolated (ELet x t e1 e2) FD i n → Isolated e1'' FD i n → Isolated (ELet x t e1'' e2) FD i n).
    { intros n [Hn Ho] [Hn1 _]. split; [|done]. cbn [expr_names] in Hn |- *. intros Hm.
      apply elem_of_cons in Hm as [->|Hm]; [apply Hn; by left|].
      apply elem_of_app in Hm as [Hm|Hm]; [apply Hn; set_solver|].
      apply elem_of_app in Hm as [Hm|Hm]; [exact (Hn1 Hm)|apply Hn; set_solver]. }
    split.
    + intros n Hn. apply Hiso; [by apply Hq|by apply Hq1].
    + intros n bd o Hs. destruct (Hb n bd o Hs) as (H1 & H2 & H3). destruct (Hb1 n bd o Hs) as (_ & _ & H3').
      split_and!; [done|done|by apply Hiso].
Qed.

(** ** 4. At the actual T-Let, step and inner package *)

Section outer.
  Context {DD : Decls} {FD : list FunDecl} {b : Boot} {Θ : Theta} {S : Store} {M : MEnv} {Eout : Ctx}.
  Context {Dstep Droot D0 : rtree TLabel} {Q : gset Region} {p : NodeAddr}.
  Context {Γ : TEnv} {Σ : LocSet} {C : CEnv} {Ω : AlCtx} {x : Var} {t1 : LTy} {E' : Ctx} {r e2 : Expr}
    {τ̂ : LTy} {Ωo : AlCtx} {Ntgt Utgt : LocSet}.
  Context {Θ'' : Theta} {S'' : Store} {M'' : MEnv} {r'' : Expr} {sd : StepData} {D1 : rtree TLabel}
    {Ωin O1 : AlCtx} {e1'' : Expr} {Σ'' : LocSet} {C'' : CEnv} {A'' : AEnv} {N'' U'' : LocSet} {A''' : AEnv}
    {V : LocSet} {D'' : rtree TLabel}.

  Local Notation Q' := (le_Q (ac_A Ω) (fill E' r) e2).

  (* the actual T-Let, general rooted *)
  Context (H : PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p (MkTyCtx Γ Σ C) Ω (ELet x t1 (fill E' r) e2) τ̂ Ωo
    Ntgt Utgt).
  (* the actual step at the whole expression, with its linked metadata *)
  Context (Hm : StepMeta DD FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' S'' M'' r'' sd).
  (* the first premise *)
  Context (HD1 : subtree_at Dstep [0] = Some D1).
  Context (Hc1 : tconcl D1 = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ωin (fill E' r) t1 O1)).
  (* induction input: the inner package at the [le_Q] restriction of the first premise *)
  Context (Hpkg : ReductPackageAt DD FD b (rs_tree Q' D1)
    (MkEJ Θ (MkTyCtx Γ Σ C) (rs_al Q' Ωin) (fill E' r) t1 (rs_al Q' O1))
    Ntgt Utgt S M Θ'' S'' M'' e1'' (ctx_comp Eout (CLet x t1 CHole e2)) E' sd Σ'' C'' A'' N'' U'' A''' V D'').
  (* induction input: the inner package's reduct is the step's *)
  Context (He1 : e1'' = fill E' r'').
  (* source hypothesis (⊢ FD_i at clause-complete bodies), read only at a call: the called declaration is typed at Θ *)
  Context (Hfun : ∀ fn locs vs, r = EApp fn locs vs → ∀ fd, fd ∈ FD → fd_name fd = fn → ∃ Nb ks,
     TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) ∧
     ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks)).
  (* induction input, beside the inner package: its input allocation's sort *)
  Context (Hs : AOfSort DD Θ'' A'').

  (** *** rp:singly *)

  Theorem le_singly : SinglyBoundAgainst (ELet x t1 e1'' e2) FD (b_atom b) (b_reg b).
  Proof using H Hm HD1 Hc1 Hpkg He1 Hfun Hs.
    pose proof Hpkg as (_ & _ & _ & _ & _ & _ & _ & _ & Hsb1 & _).
    pose proof (ph_sb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hsb.
    (* a new name of the step is absent from the old [let]: the whole expression contains it *)
    assert (Hnew : ∀ n, (∃ a, n = NAtom a ∧ a ∈ sd_atoms sd) ∨ (∃ R, n = NRegion R ∧ R ∈ sd_regions sd) ∨
        n ∉ footprint FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r → n ∉ expr_names (ELet x t1 (fill E' r) e2)).
    { intros n Hn Hin. apply (step_meta_new_out DD FD _ _ _ _ _ _ _ _ _ _ n Hm Hn).
      rewrite fill_comp. cbn [fill]. by apply expr_names_fill. }
    rewrite He1 in Hsb1 |- *.
    apply (SinglyBound_let_reduct x t1 (fill E' r) (fill E' r'') e2); [exact Hsb|exact Hsb1| |].
    - (* binders of [E'[r'']]: [E']'s, or the reduct's — old, freshened or off the footprint *)
      intros n Hn Hs0. destruct (fill_binders_inv E' r'' r n Hn) as [Hb|Hb]; [by left|].
      destruct (step_meta_reduct_binders DD FD _ _ _ _ _ _ _ _ _ _ n Hm Hs0 Hb) as [Hb'|Hn'].
      + left. by apply le_binders_fill.
      + right. by apply Hnew.
    - (* names of [E'[r'']]: [E'[r]]'s, or the reduct's per the census *)
      intros n Hn Hs0. destruct (fill_names_inv E' r'' r n Hn) as [Hb|Hb]; [by left|].
      destruct (step_meta_reduct_names DD FD _ _ _ _ _ _ _ _ _ _ n Hm Hs0 Hb)
        as [Hb'|[Hn'|[Hn'|[Hn'|Hcall]]]].
      + left. by apply expr_names_fill.
      + right. apply Hnew. by left.
      + right. apply Hnew. by right; left.
      + right. apply Hnew. by right; right.
      + (* free in the called body: isolated from the main expression by the call typing and declaration scope *)
        right. destruct Hcall as (fn & locs & vs & ts & xs & ef & Hr & Hfl & Hfree).
        destruct Hfl as (fd & Hfd & Hname & _ & _ & Hbody & _).
        destruct (Hfun fn locs vs Hr fd Hfd Hname) as (Nb & ks & Hv & Hcc).
        apply (body_free_isolated DD FD Θ _ (b_atom b) (b_reg b) fd Nb ks n Hsb Hfd Hv Hcc); [|done].
        by rewrite Hbody.
  Qed.

  (** The cross-boundary facts, read off [le_singly]: a binder of [e₁''] is
      not named by the annotation or [e₂] and not bound again in [e₂]; a
      binder of [e₂] is not named by the annotation or [e₁'']. *)
  Corollary le_cross_boundary :
    (∀ n, n ∈ expr_binders e1'' → sort_of n ≠ 2 → n ∉ lty_names t1 ∧ n ∉ expr_names e2 ∧ n ∉ expr_binders e2) ∧
    (∀ n, n ∈ expr_binders e2 → sort_of n ≠ 2 → n ∉ lty_names t1 ∧ n ∉ expr_names e1'').
  Proof using H Hm HD1 Hc1 Hpkg He1 Hfun Hs.
    pose proof le_singly as Hsb. split.
    - intros n Hn Hs0. exact (le_scope FD (b_atom b) (b_reg b) x t1 e1'' e2 n Hsb Hn Hs0).
    - intros n Hn Hs0. pose proof (SinglyBound_ScopeDisc_main _ _ _ _ Hsb) as Hsd. cbn [ScopeDisc] in Hsd.
      destruct Hsd as (_ & _ & _ & H21). apply H21. by apply elem_of_ar.
  Qed.
End outer.
