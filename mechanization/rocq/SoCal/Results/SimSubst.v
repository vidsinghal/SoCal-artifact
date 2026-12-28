(** * Simultaneous typed value substitution on typing trees

    A finite map [θ : gmap Var Val] is applied to a typing tree, node by
    node, as [vsub] applies it to a term ([stree]):
    - every node's subject becomes [vsub θₙ eₙ], with [θₙ] the map in
      effect there: a [let] or clause binder deletes its own variables
      from it for its scope, exactly as [vsub] does;
    - every node's variable environment becomes a target environment
      [Γₙ']: the root's is given, a [let] body's is [Γₙ'[x ↦ τ̂₁]], a
      clause body's [Γₙ'] bound at the clause's binders;
    - a T-Var leaf whose variable [θₙ] sends to a location becomes a
      T-Concrete-Loc leaf; every other rule tag is kept;
    - nothing else changes: [Θ], [Σ], [C], the inputs [A], [N], [U], the
      located type and the outputs of every node are the original's.

    The substitution is simultaneous: one pass, each occurrence replaced
    by its value once; a value inserted is never rewritten ([vsub] reads
    [θ] at variables of the original term only).

    [TValid_stree]: the substituted tree is valid when the root satisfies
    [SI], three conditions read at the subject:
    - [SubRel]: every variable free in the subject and typed at [τ̂] in the
      source environment is, under [θ], unchanged and typed at [τ̂] in the
      target, or sent to a variable typed at [τ̂] in the target, or sent to
      [τ̂]'s own location; variables not free are unconstrained by
      [SubRel] ([LocsIn] still applies to every entry);
    - [LocsIn]: every entry of the target environment is located in the
      node's [Σ] (positive complete-location membership; it carries the
      freshness premises of the binding rules, which read the variable
      environment);
    - [VCap]: under each [let] or clause binder, no variable free in the
      binder's scope and still mapped there is sent to a variable the
      binder binds (no capture).

    [vsub] renames no binder. Under [VCap] it is capture-avoiding; the
    general theorem is about [vsub] itself, not about an α-equivalent
    representative, and [VCap] is the hypothesis that makes the two
    agree. [tsubst] (one variable, binders renamed) is a different
    representative; lem:subst-val's statement is about it.

    Structure ([label_at_stree], [label_at_stree_inv], [role_at_stree], [ClauseComplete_stree],
    [IsTrace_stree], [MustAgree_stree]): the tree's addresses, roles and
    clause counts are the original's; every label is [slab] of the
    original's; traces and [MustAgree] are unchanged. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Results.Layout Syntax Results.Syntax Names Results.Names Envs Results.Envs Traversal Deriv
  Results.Deriv Typing Results.Typing Coherent Results.Coherent Rename Results.Rename Subst Traces
  ValSubst Results.ValSubst Results.Subst Results.SubstVal Results.AllocDomain Results.FreshenVar Results.RegionSupport.

(** ** The conditions *)

Definition SValAt (Γ' : TEnv) (v : Val) (t : LTy) : Prop :=
  match v with VVar w => Γ' !! w = Some t | VLoc l => lty_loc t = l end.

Definition SubRel (θ : gmap Var Val) (fv : Var → Prop) (Γ Γ' : TEnv) : Prop :=
  ∀ z t, fv z → Γ !! z = Some t →
    match θ !! z with None => Γ' !! z = Some t | Some v => SValAt Γ' v t end.

Definition LocsIn (Γ' : TEnv) (Σ : LocSet) : Prop := ∀ z t, Γ' !! z = Some t → lty_loc t ∈ Σ.

(** No variable free in a scope ([fv]), outside the binders [xs] and
    still mapped, is sent to a variable among [xs]. *)
Definition NoCap (θ : gmap Var Val) (fv : Var → Prop) (xs : list Var) : Prop :=
  ∀ z y, fv z → z ∉ xs → θ !! z = Some (VVar y) → y ∉ xs.

Fixpoint VCap (θ : gmap Var Val) (e : Expr) : Prop :=
  match e with
  | ELet x _ e1 e2 => VCap θ e1 ∧ VCap (delete x θ) e2 ∧ NoCap θ (λ z, FreeIn (NVar z) e2) [x]
  | ELetLoc _ _ e0 => VCap θ e0
  | ELetRegion _ _ e0 => VCap θ e0
  | ECase _ pats => (fix go (ps : list Pat) : Prop := match ps with [] => True | p :: ps' => VCapPat θ p ∧ go ps' end) pats
  | _ => True
  end
with VCapPat (θ : gmap Var Val) (p : Pat) : Prop :=
  match p with PClause _ bs e0 => VCap (foldr delete θ bs.*1) e0 ∧ NoCap θ (λ z, FreeIn (NVar z) e0) bs.*1 end.

Lemma VCap_case θ v pats i p : VCap θ (ECase v pats) → pats !! i = Some p → VCapPat θ p.
Proof.
  simpl. revert i. induction pats as [|q ps IH]; intros i H Hi; [done|].
  destruct H as [Hq Hps]. destruct i as [|i]; simpl in Hi; [by injection Hi as <-|]. by apply (IH i).
Qed.

(** ** The transform *)

Definition sjudg (θ : gmap Var Val) (Γ' : TEnv) (J : Judg) : Judg :=
  match J with
  | JExp (MkEJ Θ G Ω e t Ω') => JExp (MkEJ Θ (MkTyCtx Γ' (tc_S G) (tc_C G)) Ω (vsub θ e) t Ω')
  | JPat (MkPJ Θ s G Ω p t Ω') => JPat (MkPJ Θ s (MkTyCtx Γ' (tc_S G) (tc_C G)) Ω (vsub_pat θ p) t Ω')
  | _ => J
  end.

(** A T-Var leaf sent to a location becomes a T-Concrete-Loc leaf. *)
Definition srule (θ : gmap Var Val) (lab : TLabel) : TRule :=
  match lrule lab, lconcl lab with
  | RVar, JExp (MkEJ _ _ _ (EVal (VVar z)) _ _) => match θ !! z with Some (VLoc _) => RConcLoc | _ => RVar end
  | r, _ => r
  end.

Definition slab (θ : gmap Var Val) (Γ' : TEnv) (lab : TLabel) : TLabel :=
  MkTLabel (srule θ lab) (sjudg θ Γ' (lconcl lab)).

(** The child's map and target environment. *)
Definition schild (θ : gmap Var Val) (Γ' : TEnv) (lab : TLabel) (i : nat) : gmap Var Val * TEnv :=
  match lconcl lab with
  | JExp (MkEJ _ _ _ (ELet x t1 _ _) _ _) => if decide (i = 1) then (delete x θ, <[x := t1]> Γ') else (θ, Γ')
  | JPat (MkPJ _ _ _ _ (PClause _ bs _) _ _) => (foldr delete θ bs.*1, bind_vars Γ' bs)
  | _ => (θ, Γ')
  end.

Fixpoint stree (θ : gmap Var Val) (Γ' : TEnv) (t : rtree TLabel) : rtree TLabel :=
  match t with
  | RNode lab ks => RNode (slab θ Γ' lab) (gomap (λ i k, stree (schild θ Γ' lab i).1 (schild θ Γ' lab i).2 k) 0 ks)
  end.

Lemma stree_node θ Γ' lab ks :
  stree θ Γ' (RNode lab ks) = RNode (slab θ Γ' lab) (imap (λ i k, stree (schild θ Γ' lab i).1 (schild θ Γ' lab i).2 k) ks).
Proof. simpl. by rewrite gomap_imap. Qed.

Lemma tconcl_stree θ Γ' t : tconcl (stree θ Γ' t) = sjudg θ Γ' (tconcl t).
Proof. by destruct t. Qed.

Lemma rlabel_stree θ Γ' t : rlabel (stree θ Γ' t) = slab θ Γ' (rlabel t).
Proof. by destruct t. Qed.

(** The rule tag is kept, but at a T-Var leaf sent to a location. *)
Lemma srule_cases θ lab :
  srule θ lab = lrule lab ∨
  (lrule lab = RVar ∧ srule θ lab = RConcLoc ∧
   ∃ Θ G Ω z t Ω' l, lconcl lab = JExp (MkEJ Θ G Ω (EVal (VVar z)) t Ω') ∧ θ !! z = Some (VLoc l)).
Proof.
  destruct lab as [r J]. unfold srule. simpl. destruct r; try by left.
  destruct J as [[Θ G Ω e t Ω']| | |]; try by left. destruct e as [[z|l]| | | | | |]; try by left.
  destruct (θ !! z) as [[w|l]|] eqn:E; try by left. right. split_and!; [done|done|]. by do 7 eexists.
Qed.

(** ** Small facts *)

Lemma SubRel_mono θ (fv fv' : Var → Prop) Γ Γ' : (∀ z, fv' z → fv z) → SubRel θ fv Γ Γ' → SubRel θ fv' Γ Γ'.
Proof. intros Hs H z t Hz. by apply H, Hs. Qed.


Lemma lookup_bind_vars_same Γ Γ' bs z : z ∈ bs.*1 → bind_vars Γ bs !! z = bind_vars Γ' bs !! z.
Proof.
  unfold bind_vars. revert Γ Γ'. induction bs as [|[y s] bs IH]; intros Γ Γ' Hz; simpl in *; [set_solver|].
  destruct (decide (z ∈ bs.*1)) as [Hin|Hout]; [by apply IH|].
  apply elem_of_cons in Hz as [->|Hz]; [|done].
  rewrite !(lookup_bind_vars_notin _ bs y) by done. by rewrite !lookup_insert.
Qed.

Lemma LocsIn_insert Γ' Σ x t1 : LocsIn Γ' Σ → LocsIn (<[x := t1]> Γ') (Σ ∪ {[lty_loc t1]}).
Proof.
  intros H z t Hz. destruct (decide (z = x)) as [->|Hne].
  - rewrite lookup_insert in Hz. injection Hz as <-. set_solver.
  - rewrite lookup_insert_ne in Hz by done. apply elem_of_union_l. by apply (H z).
Qed.

Lemma LocsIn_bind Γ' Σ bs : LocsIn Γ' Σ → LocsIn (bind_vars Γ' bs) (bind_locs Σ bs).
Proof.
  intros H z t Hz. unfold bind_locs. apply bind_vars_entries in Hz as [Hz|(b & Hb & <-)].
  - apply elem_of_union_l. by apply (H z).
  - apply elem_of_union_r, elem_of_list_to_set, elem_of_list_fmap. by exists b.
Qed.

Lemma SubRel_let θ x t1 e2 Γ Γ' :
  SubRel θ (λ z, FreeIn (NVar z) e2 ∧ z ≠ x) Γ Γ' → NoCap θ (λ z, FreeIn (NVar z) e2) [x] →
  SubRel (delete x θ) (λ z, FreeIn (NVar z) e2) (<[x := t1]> Γ) (<[x := t1]> Γ').
Proof.
  intros H Hc z t Hz Hl. destruct (decide (z = x)) as [->|Hne].
  - rewrite lookup_insert in Hl. injection Hl as <-. rewrite lookup_delete. apply lookup_insert.
  - rewrite lookup_insert_ne in Hl by done. rewrite lookup_delete_ne by done.
    specialize (H z t (conj Hz Hne) Hl). destruct (θ !! z) as [[w|l]|] eqn:E; simpl in *.
    + rewrite lookup_insert_ne; [done|]. intros Hw. apply (Hc z w Hz); [set_solver|done|]. rewrite Hw. set_solver.
    + done.
    + by rewrite lookup_insert_ne.
Qed.

Lemma SubRel_pat θ bs e0 Γ Γ' :
  SubRel θ (λ z, FreeIn (NVar z) e0 ∧ z ∉ bs.*1) Γ Γ' → NoCap θ (λ z, FreeIn (NVar z) e0) bs.*1 →
  SubRel (foldr delete θ bs.*1) (λ z, FreeIn (NVar z) e0) (bind_vars Γ bs) (bind_vars Γ' bs).
Proof.
  intros H Hc z t Hz Hl. rewrite lookup_foldr_delete. destruct (decide (z ∈ bs.*1)) as [Hin|Hout].
  - by rewrite <-(lookup_bind_vars_same Γ Γ' bs z Hin).
  - rewrite lookup_bind_vars_notin in Hl by done. specialize (H z t (conj Hz Hout) Hl).
    destruct (θ !! z) as [[w|l]|] eqn:E; simpl in *.
    + rewrite lookup_bind_vars_notin; [done|]. by apply (Hc z w Hz Hout E).
    + done.
    + by rewrite lookup_bind_vars_notin.
Qed.

Lemma FreeIn_var_val z v : FreeIn (NVar z) (EVal v) ↔ v = VVar z.
Proof.
  simpl. destruct v as [y|[a [R π]]]; simpl.
  - split; [intros [= ->]%elem_of_list_singleton; done|intros [= ->]; by left].
  - unfold loc_names, pos_names. simpl. split; [|done]. set_solver.
Qed.

Lemma FreeIn_args z v (args : list Val) : FreeIn (NVar z) (EVal v) → v ∈ args → NVar z ∈ mjoin (val_names <$> args).
Proof. simpl. intros Hz Hv. apply elem_of_list_join. exists (val_names v). split; [done|]. by apply elem_of_list_fmap_1. Qed.

Lemma pat_con_vsub θ (pats : list Pat) : pat_con <$> List.map (vsub_pat θ) pats = pat_con <$> pats.
Proof. induction pats as [|[K bs e] ps IH]; simpl; [done|]. by f_equal. Qed.

(** ** The invariant *)

Definition SI (θ : gmap Var Val) (Γ' : TEnv) (J : Judg) : Prop :=
  match J with
  | JExp (MkEJ _ (MkTyCtx Γ Σ _) _ e _ _) => SubRel θ (λ z, FreeIn (NVar z) e) Γ Γ' ∧ LocsIn Γ' Σ ∧ VCap θ e
  | JPat (MkPJ _ _ (MkTyCtx Γ Σ _) _ p _ _) => SubRel θ (λ z, FreeInPat (NVar z) p) Γ Γ' ∧ LocsIn Γ' Σ ∧ VCapPat θ p
  | _ => False
  end.

Lemma ExpPrem_s Θ Γ Σ C PA PN PU e t PO c θ Γ' :
  ExpPrem Θ (eq (MkTyCtx Γ Σ C)) PA PN PU e t PO c →
  ExpPrem Θ (eq (MkTyCtx Γ' Σ C)) PA PN PU (vsub θ e) t PO (sjudg θ Γ' c).
Proof.
  destruct c as [[Θc Gc [Ac Nc Uc] ec tc Oc]| | |]; simpl; try done.
  intros (-> & <- & HA & HN & HU & -> & -> & HO). simpl. by split_and!.
Qed.

Lemma PatPrem_s Θ s Γ Σ C PA PN PU p t PO c θ Γ' :
  PatPrem Θ s (eq (MkTyCtx Γ Σ C)) PA PN PU p t PO c →
  PatPrem Θ s (eq (MkTyCtx Γ' Σ C)) PA PN PU (vsub_pat θ p) t PO (sjudg θ Γ' c).
Proof.
  destruct c as [|[Θc sc Gc [Ac Nc Uc] pc tc Oc]| |]; simpl; try done.
  intros (-> & -> & <- & HA & HN & HU & -> & -> & HO). simpl. by split_and!.
Qed.

Lemma SI_ExpPrem Θ Γ Σ C PA PN PU e t PO c θ Γ' :
  ExpPrem Θ (eq (MkTyCtx Γ Σ C)) PA PN PU e t PO c →
  SubRel θ (λ z, FreeIn (NVar z) e) Γ Γ' → LocsIn Γ' Σ → VCap θ e → SI θ Γ' c.
Proof.
  destruct c as [[Θc Gc [Ac Nc Uc] ec tc Oc]| | |]; simpl; try done.
  intros (-> & <- & _ & _ & _ & -> & -> & _) H1 H2 H3. simpl. by split_and!.
Qed.

Lemma SI_PatPrem Θ s Γ Σ C PA PN PU p t PO c θ Γ' :
  PatPrem Θ s (eq (MkTyCtx Γ Σ C)) PA PN PU p t PO c →
  SubRel θ (λ z, FreeInPat (NVar z) p) Γ Γ' → LocsIn Γ' Σ → VCapPat θ p → SI θ Γ' c.
Proof.
  destruct c as [|[Θc sc Gc [Ac Nc Uc] pc tc Oc]| |]; simpl; try done.
  intros (-> & -> & <- & _ & _ & _ & -> & -> & _) H1 H2 H3. simpl. by split_and!.
Qed.

Lemma lookup_stree_children θ Γ' lab ks i k :
  ks !! i = Some k →
  imap (λ i k, stree (schild θ Γ' lab i).1 (schild θ Γ' lab i).2 k) ks !! i =
    Some (stree (schild θ Γ' lab i).1 (schild θ Γ' lab i).2 k).
Proof. intros H. by rewrite list_lookup_imap, H. Qed.

(** ** Validity *)

Section valid.
  Context (DD : Decls) (FD : list FunDecl).

  Theorem TValid_stree t θ Γ' : TValid DD FD t → SI θ Γ' (tconcl t) → TValid DD FD (stree θ Γ' t).
  Proof.
    revert θ Γ'. induction t as [lab ks IH] using rtree_ind'. intros θ Γ' Hv HI.
    assert (IHk : ∀ k θ' Γ'', k ∈ ks → TValid DD FD k → SI θ' Γ'' (tconcl k) → TValid DD FD (stree θ' Γ'' k))
      by (rewrite Forall_forall in IH; intros; by apply IH).
    rewrite stree_node.
    destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - (* T-Var *)
      destruct j as [Θ [Γ Σ C] Ω e t Ω']. apply adequacy_Var in Hv as [Hr ->].
      destruct e as [[z|l]| | | | | |]; try done. simpl in HI. destruct HI as (HS & HL & _).
      destruct Hr as (Hz & HSz & HT & HΩ).
      specialize (HS z t (proj2 (FreeIn_var_val z (VVar z)) eq_refl) Hz).
      unfold slab, srule, sjudg. cbn [lrule lconcl tc_S tc_C vsub sv imap].
      destruct (θ !! z) as [[w|l]|] eqn:E; simpl in HS.
      + apply adequacy_Var. split; [|done]. simpl. by split_and!.
      + apply adequacy_ConcLoc. split; [|done]. simpl. subst l. by split_and!.
      + apply adequacy_Var. split; [|done]. simpl. by split_and!.
    - (* T-Concrete-Loc *)
      destruct j as [Θ [Γ Σ C] Ω e t Ω']. apply adequacy_ConcLoc in Hv as [Hr ->].
      destruct e as [[z|l]| | | | | |]; try done.
      all: unfold slab, srule, sjudg; cbn [lrule lconcl tc_S tc_C vsub sv imap];
        apply adequacy_ConcLoc; split; [exact Hr|done].
    - (* T-App *)
      destruct Hs as (ts & xs & ef & Θ & [Γ Σ C] & Ω & fn & locs & args & t & Ω' & ->).
      apply adequacy_App in Hv as (Hr & Hlen & Hks). simpl in HI. destruct HI as (HS & HL & _).
      unfold slab, srule, sjudg. cbn [lrule lconcl tc_S tc_C vsub].
      apply adequacy_App. split_and!.
      + apply (Rule_App_env DD FD ts xs ef Θ Γ _ Σ C Ω fn locs args); [by rewrite length_fmap|exact Hr].
      + by rewrite length_imap, length_fmap.
      + intros i v k Hvi Hk. rewrite list_lookup_fmap in Hvi. apply fmap_Some in Hvi as (v0 & Hvi & ->).
        rewrite list_lookup_imap in Hk. destruct (ks !! i) as [k0|] eqn:Hk0; [|done]. injection Hk as <-.
        destruct (Hks i v0 k0 Hvi Hk0) as (Hv0 & a & l' & Ha & Hl' & Hp). split.
        * apply IHk; [by eapply elem_of_list_lookup_2|done|]. eapply SI_ExpPrem; [exact Hp| |done|done].
          eapply SubRel_mono; [|exact HS]. intros z Hz. simpl. right.
          apply (FreeIn_args z v0); [done|by eapply elem_of_list_lookup_2].
        * exists a, l'. split_and!; [done|done|]. rewrite tconcl_stree. by eapply (ExpPrem_s _ _ _ _ _ _ _ (EVal v0)).
    - (* T-DataConstructor *)
      destruct Hs as (τs & Ls & Ls' & Θ & [Γ Σ C] & Ω & K & l & args & t & Ω' & ->).
      apply adequacy_Data in Hv as (Hr & Hlen & Hks). simpl in HI. destruct HI as (HS & HL & _).
      unfold slab, srule, sjudg. cbn [lrule lconcl tc_S tc_C vsub].
      apply adequacy_Data. split_and!.
      + apply (Rule_Data_env DD τs Ls Ls' Θ Γ _ Σ C Ω K l args); [by rewrite length_fmap|exact Hr].
      + by rewrite length_imap, length_fmap.
      + intros i v k Hvi Hk. rewrite list_lookup_fmap in Hvi. apply fmap_Some in Hvi as (v0 & Hvi & ->).
        rewrite list_lookup_imap in Hk. destruct (ks !! i) as [k0|] eqn:Hk0; [|done]. injection Hk as <-.
        destruct (Hks i v0 k0 Hvi Hk0) as (Hv0 & H1 & H2).
        assert (HSk : SubRel θ (λ z, FreeIn (NVar z) (EVal v0)) Γ Γ').
        { eapply SubRel_mono; [|exact HS]. intros z Hz. simpl. right.
          apply (FreeIn_args z v0); [done|by eapply elem_of_list_lookup_2]. }
        split_and!.
        * apply IHk; [by eapply elem_of_list_lookup_2|done|].
          destruct (decide (i < num_factored τs (lty_ty t))) as [Hi|Hi].
          -- destruct (H1 Hi) as (τj & _ & Hp). by eapply SI_ExpPrem.
          -- destruct (H2 ltac:(lia)) as (a & _ & Hp). by eapply SI_ExpPrem.
        * intros Hi. destruct (H1 Hi) as (τj & Hτ & Hp). exists τj. split; [done|]. rewrite tconcl_stree.
          by eapply (ExpPrem_s _ _ _ _ _ _ _ (EVal v0)).
        * intros Hi. destruct (H2 Hi) as (a & Ha & Hp). exists a. split; [done|]. rewrite tconcl_stree.
          by eapply (ExpPrem_s _ _ _ _ _ _ _ (EVal v0)).
    - (* T-Let *)
      destruct Hs as (mid & Θ & Γ & Σ & C & Ω & x & t1 & e1 & e2 & t & Ω' & ->).
      apply adequacy_Let in Hv as (k0 & k1 & -> & Hv0 & Hv1 & H0 & H1). simpl in HI.
      destruct HI as (HS & HL & Hc1 & Hc2 & Hcap).
      unfold slab, srule, sjudg. cbn [lrule lconcl tc_S tc_C vsub imap].
      change (schild θ Γ' _ 0) with (θ, Γ'). change (schild θ Γ' _ 1) with (delete x θ, <[x := t1]> Γ').
      cbn [fst snd]. apply adequacy_Let. exists (stree θ Γ' k0), (stree (delete x θ) (<[x := t1]> Γ') k1).
      split_and!.
      + done.
      + apply IHk; [by left|done|]. eapply SI_ExpPrem; [exact H0| |done|done].
        eapply SubRel_mono; [|exact HS]. intros z Hz. simpl. by right; left.
      + apply IHk; [by right; left|done|]. eapply SI_ExpPrem; [exact H1| | |done].
        * apply SubRel_let; [|done]. eapply SubRel_mono; [|exact HS]. intros z [Hz Hne]. simpl. right; right.
          split; [done|congruence].
        * by apply LocsIn_insert.
      + rewrite tconcl_stree. by eapply ExpPrem_s.
      + rewrite tconcl_stree. by eapply ExpPrem_s.
    - (* T-Pattern *)
      destruct Hs as (Θ & s0 & Γ & Σ & C & Ω & K & bs & e & t & Ω' & ->).
      apply adequacy_Pattern in Hv as (Hr & k & -> & Hvk & Hp). simpl in HI. destruct HI as (HS & HL & Hc & Hcap).
      unfold slab, srule, sjudg. cbn [lrule lconcl tc_S tc_C vsub_pat imap].
      change (schild θ Γ' _ 0) with (foldr delete θ bs.*1, bind_vars Γ' bs). cbn [fst snd].
      apply adequacy_Pattern. split.
      + destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6). split_and!; try done.
        intros i b Hb. eapply FreshCtx_tenv; [intros z [=]|exact HL|exact (H2 i b Hb)].
      + exists (stree (foldr delete θ bs.*1) (bind_vars Γ' bs) k). split_and!; [done| |].
        * apply IHk; [by left|done|]. eapply SI_ExpPrem; [exact Hp| | |done].
          -- apply SubRel_pat; [|done]. eapply SubRel_mono; [|exact HS]. intros z [Hz Hout]. simpl. right.
             split; [done|]. intros b Hb. split; [|done]. intros [= ->]. apply Hout. by apply elem_of_list_fmap_1.
          -- by apply LocsIn_bind.
        * rewrite tconcl_stree. by eapply ExpPrem_s.
    - (* T-Case *)
      destruct Hs as (s0 & Θ & [Γ Σ C] & Ω & v & pats & t & Ω' & ->).
      apply adequacy_Case in Hv as (Hr & Hlen & (k0 & Hk0 & Hv0 & Hp0) & Hks). simpl in HI.
      destruct HI as (HS & HL & Hc).
      unfold slab, srule, sjudg. cbn [lrule lconcl tc_S tc_C vsub].
      apply adequacy_Case. split_and!.
      + unfold Rule_Case in *. simpl in *. rewrite pat_con_vsub. exact Hr.
      + by rewrite length_imap, length_map.
      + exists (stree θ Γ' k0). split_and!.
        * by rewrite list_lookup_imap, Hk0.
        * apply IHk; [by eapply elem_of_list_lookup_2|done|]. eapply SI_ExpPrem; [exact Hp0| |done|done].
          eapply SubRel_mono; [|exact HS]. intros z Hz. simpl. by left.
        * rewrite tconcl_stree. by eapply (ExpPrem_s _ _ _ _ _ _ _ (EVal v)).
      + intros i p k Hpi Hk.
        assert (Hm : ∀ l : list Pat, List.map (vsub_pat θ) l = vsub_pat θ <$> l) by (induction l as [|a l IHl]; [done|]; cbn [List.map]; rewrite IHl; done).
        rewrite Hm, list_lookup_fmap in Hpi. apply fmap_Some in Hpi as (p0 & Hpi & ->).
        rewrite list_lookup_imap in Hk. destruct (ks !! S i) as [k1|] eqn:Hk1; [|done]. injection Hk as <-.
        destruct (Hks i p0 k1 Hpi Hk1) as (Hv1 & Hp1). split.
        * apply IHk; [by eapply elem_of_list_lookup_2|done|]. eapply SI_PatPrem; [exact Hp1| |done|].
          -- eapply SubRel_mono; [|exact HS]. intros z Hz. by eapply FreeIn_case_clause.
          -- by apply (VCap_case θ v pats i).
        * rewrite tconcl_stree. by eapply PatPrem_s.
    - (* T-LetLoc-Start *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & R & τ & e & t & Ω' & ->).
      apply adequacy_Start in Hv as (Hr & k & -> & Hvk & Hp). simpl in HI. destruct HI as (HS & HL & Hc).
      unfold slab, srule, sjudg. cbn [lrule lconcl tc_S tc_C vsub imap].
      apply adequacy_Start. split; [by eapply Rule_Start_env|].
      exists (stree θ Γ' k). split_and!; [done| |].
      + apply IHk; [by left|done|]. eapply SI_ExpPrem; [exact Hp| |done|done].
        eapply SubRel_mono; [|exact HS]. intros z Hz. simpl. right; right. split; [done|discriminate].
      + rewrite tconcl_stree. by eapply ExpPrem_s.
    - (* T-LetLoc-Advance-Tags *)
      destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l & l' & K & e & t & Ω' & ->).
      apply adequacy_Tags in Hv as (Hr & k & -> & Hvk & Hp). simpl in HI. destruct HI as (HS & HL & Hc).
      unfold slab, srule, sjudg. cbn [lrule lconcl tc_S tc_C vsub imap].
      apply adequacy_Tags. split; [by eapply Rule_Tags_env|].
      exists (stree θ Γ' k). split_and!; [done| |].
      + apply IHk; [by left|done|]. eapply SI_ExpPrem; [exact Hp| |done|done].
        eapply SubRel_mono; [|exact HS]. intros z Hz. simpl. right; right. split; [done|discriminate].
      + rewrite tconcl_stree. by eapply ExpPrem_s.
    - (* T-LetLoc-Advance-Field *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & l' & K & jj & t0 & e & t & Ω' & ->).
      apply adequacy_Field in Hv as (Hr & k & -> & Hvk & Hp). simpl in HI. destruct HI as (HS & HL & Hc).
      unfold slab, srule, sjudg. cbn [lrule lconcl tc_S tc_C vsub imap].
      apply adequacy_Field. split; [by eapply Rule_Field_env|].
      exists (stree θ Γ' k). split_and!; [done| |].
      + apply IHk; [by left|done|]. eapply SI_ExpPrem; [exact Hp| |done|done].
        eapply SubRel_mono; [|exact HS]. intros z Hz. simpl. right; right. split; [done|discriminate].
      + rewrite tconcl_stree. by eapply ExpPrem_s.
    - (* T-LetLoc-After *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & t' & e & t & Ω' & ->).
      apply adequacy_After in Hv as (Hr & k & -> & Hvk & Hp). simpl in HI. destruct HI as (HS & HL & Hc).
      unfold slab, srule, sjudg. cbn [lrule lconcl tc_S tc_C vsub imap].
      apply adequacy_After. split; [by eapply Rule_After_env|].
      exists (stree θ Γ' k). split_and!; [done| |].
      + apply IHk; [by left|done|]. eapply SI_ExpPrem; [exact Hp| |done|done].
        eapply SubRel_mono; [|exact HS]. intros z Hz. simpl. right; right. split; [done|discriminate].
      + rewrite tconcl_stree. by eapply ExpPrem_s.
    - (* T-LetRegion *)
      destruct Hs as (A2 & U2 & Θ & [Γ Σ C] & A & N & U & R & τa & e & t & Ω' & ->).
      apply adequacy_LetRegion in Hv as (Hr & k & -> & Hvk & Hp). simpl in HI. destruct HI as (HS & HL & Hc).
      unfold slab, srule, sjudg. cbn [lrule lconcl tc_S tc_C vsub imap].
      apply adequacy_LetRegion. split; [by eapply Rule_LetRegion_env|].
      exists (stree θ Γ' k). split_and!; [done| |].
      + apply IHk; [by left|done|]. eapply SI_ExpPrem; [exact Hp| |done|done].
        eapply SubRel_mono; [|exact HS]. intros z Hz. simpl. split; [done|discriminate].
      + rewrite tconcl_stree. by eapply ExpPrem_s.
    - (* T-FunctionDef: not an expression judgment *)
      destruct Hs as (Nb & Θ & fd & ->). done.
    - destruct Hs as (R & L & Θ & P & t & Ω' & ->). done.
  Qed.
End valid.

(** ** Structure *)

Lemma subtree_at_stree t θ Γ' p :
  (subtree_at t p = None ↔ subtree_at (stree θ Γ' t) p = None) ∧
  ∀ u, subtree_at t p = Some u → ∃ θ' Γ'', subtree_at (stree θ Γ' t) p = Some (stree θ' Γ'' u).
Proof.
  revert t θ Γ'. induction p as [|i p IH]; intros [lab ks] θ Γ'.
  - split; [done|]. intros u [= <-]. by exists θ, Γ'.
  - rewrite stree_node. simpl. rewrite list_lookup_imap. destruct (ks !! i) as [k|]; simpl; [apply IH|].
    split; [done|]. by intros u.
Qed.

Lemma label_at_stree t θ Γ' p lab :
  label_at t p = Some lab → ∃ θ' Γ'', label_at (stree θ Γ' t) p = Some (slab θ' Γ'' lab).
Proof.
  unfold label_at. intros Hl. destruct (subtree_at t p) as [[lab' ks]|] eqn:E; simpl in Hl; [|done].
  injection Hl as <-. destruct (proj2 (subtree_at_stree t θ Γ' p) _ E) as (θ' & Γ'' & ->). exists θ', Γ''.
  by rewrite stree_node.
Qed.

Lemma label_at_stree_inv t θ Γ' p lab' :
  label_at (stree θ Γ' t) p = Some lab' → ∃ θ' Γ'' lab, label_at t p = Some lab ∧ lab' = slab θ' Γ'' lab.
Proof.
  unfold label_at. intros Hl. destruct (subtree_at t p) as [u|] eqn:E.
  - destruct (proj2 (subtree_at_stree t θ Γ' p) _ E) as (θ' & Γ'' & Hs). rewrite Hs in Hl. destruct u as [lab ks].
    rewrite stree_node in Hl. simpl in Hl. injection Hl as <-. exists θ', Γ'', lab. by split.
  - apply (subtree_at_stree t θ Γ' p) in E. by rewrite E in Hl.
Qed.

Lemma IsNode_stree t θ Γ' p : IsNode (stree θ Γ' t) p ↔ IsNode t p.
Proof.
  unfold IsNode. destruct (subtree_at t p) as [u|] eqn:E.
  - destruct (proj2 (subtree_at_stree t θ Γ' p) _ E) as (θ' & Γ'' & ->). split; by eexists.
  - apply (subtree_at_stree t θ Γ' p) in E. rewrite E. split; by intros [].
Qed.

(** The judgment's interface: [sjudg] changes the variable environment
    and the subject only. *)
Lemma sjudg_exp θ Γ' Θ G Ω e t Ω' :
  sjudg θ Γ' (JExp (MkEJ Θ G Ω e t Ω')) = JExp (MkEJ Θ (MkTyCtx Γ' (tc_S G) (tc_C G)) Ω (vsub θ e) t Ω').
Proof. done. Qed.

Lemma child_role_slab θ Γ' lab i : child_role (slab θ Γ' lab) i = child_role lab i.
Proof.
  destruct (srule_cases θ lab) as [H|(H1 & H2 & _)]; unfold child_role, slab; simpl.
  - rewrite H. destruct (lrule lab); try done. destruct (lconcl lab) as [[]|[]| |]; done.
  - by rewrite H1, H2.
Qed.

Lemma role_at_stree t θ Γ' p : role_at (stree θ Γ' t) p = role_at t p.
Proof.
  unfold role_at. destruct p as [|i p]; [done|]. destruct (last (i :: p)) as [j|]; [|done].
  match goal with |- context [label_at t ?q] => destruct (label_at t q) as [lab|] eqn:E end.
  - destruct (label_at_stree t θ Γ' _ lab E) as (θ' & Γ'' & ->). simpl. by rewrite child_role_slab.
  - match goal with |- context [label_at (stree θ Γ' t) ?q] => destruct (label_at (stree θ Γ' t) q) as [lab'|] eqn:E' end;
      [|done].
    destruct (label_at_stree_inv t θ Γ' _ lab' E') as (θ' & Γ'' & lab & Hl & _). congruence.
Qed.

Lemma case_clauses_slab θ Γ' lab : case_clauses (slab θ Γ' lab) = case_clauses lab.
Proof.
  destruct lab as [r [[Θ G Ω e t Ω']|[]| |]]; destruct r; unfold case_clauses, slab, srule, sjudg; simpl; try done;
    destruct e as [[z|l]| | | | | |]; simpl; try done; try (by destruct (θ !! z) as [[]|]).
  by rewrite length_map.
Qed.

Theorem ClauseComplete_stree t θ Γ' : ClauseComplete t → ClauseComplete (stree θ Γ' t).
Proof.
  intros Hcc p lab' n Hl Hn. destruct (label_at_stree_inv t θ Γ' p lab' Hl) as (θ' & Γ'' & lab & Hl0 & ->).
  rewrite case_clauses_slab in Hn. by apply (Hcc p lab).
Qed.

(** ** Traces and [MustAgree] *)

Lemma rule_name_slab θ Γ' lab :
  rule_name (lrule (slab θ Γ' lab)) = rule_name (lrule lab) ∨
  (rule_name (lrule lab) = NVarR ∧ rule_name (lrule (slab θ Γ' lab)) = NConcLocR).
Proof.
  unfold slab. simpl. destruct (srule_cases θ lab) as [H|(H1 & H2 & _)]; [left; by rewrite H|right; by rewrite H1, H2].
Qed.

Lemma own_block_slab DD θ Γ' lab : own_block DD (slab θ Γ' lab) = own_block DD lab.
Proof.
  destruct lab as [r [[Θ G Ω e t Ω']|[]| |]]; destruct r; unfold own_block, slab, srule, sjudg; simpl; try done;
    destruct e as [[z|l]| | | | [] | |]; simpl; try done; by destruct (θ !! z) as [[]|].
Qed.

Lemma letregion_of_slab θ Γ' lab : letregion_of (slab θ Γ' lab) = letregion_of lab.
Proof.
  unfold letregion_of, slab, sjudg. simpl. destruct (lconcl lab) as [[Θ G Ω e t Ω']|[]| |]; simpl; try done.
  destruct e; reflexivity.
Qed.

Lemma OwnRead_slab DD θ Γ' lab q : OwnRead DD (slab θ Γ' lab) q ↔ OwnRead DD lab q.
Proof. unfold OwnRead. by rewrite own_block_slab. Qed.

Lemma OwnWrite_slab DD θ Γ' lab q : OwnWrite DD (slab θ Γ' lab) q ↔ OwnWrite DD lab q.
Proof. unfold OwnWrite. by rewrite own_block_slab. Qed.

Lemma imap_single {A B} (f : nat → A → B) (ks : list A) y : imap f ks = [y] → ∃ x, ks = [x] ∧ y = f 0 x.
Proof. destruct ks as [|x [|x' ks]]; simpl; try done. intros [= <-]. by exists x. Qed.

Lemma imap_pair {A B} (f : nat → A → B) (ks : list A) y0 y1 :
  imap f ks = [y0; y1] → ∃ x0 x1, ks = [x0; x1] ∧ y0 = f 0 x0 ∧ y1 = f 1 x1.
Proof. destruct ks as [|x0 [|x1 [|x2 ks]]]; simpl; try done. intros [= <- <-]. by exists x0, x1. Qed.

Section traces.
  Context (DD : Decls).

  Lemma leaf_rule_slab θ Γ' lab : leaf_rule (rule_name (lrule lab)) → leaf_rule (rule_name (lrule (slab θ Γ' lab))).
  Proof. intros H. destruct (rule_name_slab θ Γ' lab) as [->|[_ ->]]; [done|]. by right; left. Qed.

  Lemma IsTrace_stree_fwd t tr : IsTrace DD t tr → ∀ θ Γ', IsTrace DD (stree θ Γ' t) tr.
  Proof.
    induction 1 as [lab ks Hr|lab k tr Hr Hk IH|lab k tr Hr Hk IH|lab k tr R Hr HR Hk IH
      |lab k0 k1 tr0 tr1 Hr H0 IH0 H1 IH1|lab ks i k tr Hr Hi Hki Hk IH]; intros θ Γ'; rewrite stree_node.
    - rewrite <-(own_block_slab DD θ Γ'). apply IT_leaf. by apply leaf_rule_slab.
    - cbn [imap]. rewrite <-(own_block_slab DD θ Γ' lab). apply IT_prefix; [|apply IH].
      destruct (rule_name_slab θ Γ' lab) as [->|[H _]]; [done|]. rewrite H in Hr. by destruct Hr as [?|[?|[?|?]]].
    - cbn [imap]. apply IT_pattern; [|apply IH]. destruct (rule_name_slab θ Γ' lab) as [->|[H _]]; [done|congruence].
    - cbn [imap]. apply (IT_letregion _ _ _ _ R); [| |apply IH].
      + destruct (rule_name_slab θ Γ' lab) as [->|[H _]]; [done|congruence].
      + by rewrite letregion_of_slab.
    - cbn [imap]. apply IT_let; [|apply IH0|apply IH1]. destruct (rule_name_slab θ Γ' lab) as [->|[H _]]; [done|congruence].
    - apply (IT_case _ _ _ i (stree (schild θ Γ' lab i).1 (schild θ Γ' lab i).2 k)); [| |by rewrite list_lookup_imap, Hki|apply IH].
      + destruct (rule_name_slab θ Γ' lab) as [->|[H _]]; [done|congruence].
      + done.
  Qed.

  Lemma IsTrace_stree_bwd t : ∀ θ Γ' tr, IsTrace DD (stree θ Γ' t) tr → IsTrace DD t tr.
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros θ Γ' tr H.
    assert (IHk : ∀ i k, ks !! i = Some k → ∀ θ' Γ'' tr', IsTrace DD (stree θ' Γ'' k) tr' → IsTrace DD k tr').
    { intros i k Hk. rewrite Forall_forall in IH. apply IH. by eapply elem_of_list_lookup_2. }
    rewrite stree_node in H.
    remember (RNode (slab θ Γ' lab) (imap (λ i k, stree (schild θ Γ' lab i).1 (schild θ Γ' lab i).2 k) ks)) as u eqn:Hu.
    destruct H as [lab' ks' Hr|lab' k' tr0 Hr Hk|lab' k' tr0 Hr Hk|lab' k' tr0 R Hr HR Hk
      |lab' k0' k1' tr0 tr1 Hr H0 H1|lab' ks' i k' tr0 Hr Hi Hki Hk]; injection Hu as -> Hks.
    - rewrite own_block_slab. apply IT_leaf. destruct (rule_name_slab θ Γ' lab) as [<-|[H _]]; [done|]. rewrite H. by left.
    - symmetry in Hks. destruct (imap_single _ _ _ Hks) as (k & -> & ->). rewrite own_block_slab. apply IT_prefix.
      + destruct (rule_name_slab θ Γ' lab) as [<-|[_ H]]; [done|]. rewrite H in Hr. by destruct Hr as [?|[?|[?|?]]].
      + by apply (IHk 0 k eq_refl _ _ _ Hk).
    - symmetry in Hks. destruct (imap_single _ _ _ Hks) as (k & -> & ->). apply IT_pattern.
      + destruct (rule_name_slab θ Γ' lab) as [<-|[_ H]]; [done|congruence].
      + by apply (IHk 0 k eq_refl _ _ _ Hk).
    - symmetry in Hks. destruct (imap_single _ _ _ Hks) as (k & -> & ->). apply (IT_letregion _ _ _ _ R).
      + destruct (rule_name_slab θ Γ' lab) as [<-|[_ H]]; [done|congruence].
      + by rewrite <-(letregion_of_slab θ Γ').
      + by apply (IHk 0 k eq_refl _ _ _ Hk).
    - symmetry in Hks. destruct (imap_pair _ _ _ _ Hks) as (k0 & k1 & -> & -> & ->). apply IT_let.
      + destruct (rule_name_slab θ Γ' lab) as [<-|[_ H]]; [done|congruence].
      + by apply (IHk 0 k0 eq_refl _ _ _ H0).
      + by apply (IHk 1 k1 eq_refl _ _ _ H1).
    - subst ks'. rewrite list_lookup_imap in Hki. destruct (ks !! i) as [k|] eqn:Ek; [|done]. injection Hki as <-.
      apply (IT_case _ _ _ i k).
      + destruct (rule_name_slab θ Γ' lab) as [<-|[_ H]]; [done|congruence].
      + done.
      + done.
      + by apply (IHk i k Ek _ _ _ Hk).
  Qed.

  Theorem IsTrace_stree t θ Γ' tr : IsTrace DD (stree θ Γ' t) tr ↔ IsTrace DD t tr.
  Proof. split; [apply IsTrace_stree_bwd|intros H; by apply IsTrace_stree_fwd]. Qed.

  Lemma W_stree t θ Γ' q : W DD (stree θ Γ' t) q ↔ W DD t q.
  Proof. unfold W. split; intros (tr & H & Hw); exists tr; split; try done; by apply IsTrace_stree in H || apply IsTrace_stree. Qed.

  Lemma FirstRead_stree t θ Γ' q : FirstRead DD (stree θ Γ' t) q ↔ FirstRead DD t q.
  Proof. unfold FirstRead. split; intros (tr & H & Hw); exists tr; split; try done; by apply IsTrace_stree in H || apply IsTrace_stree. Qed.

  Lemma map_fmap_list {A B} (g : A → B) (l : list A) : List.map g l = g <$> l.
  Proof. induction l as [|x l IHl]; [done|]. cbn [List.map]. by rewrite IHl. Qed.

  Theorem MustAgree_stree t : ∀ θ Γ' q, MustAgree DD (stree θ Γ' t) q ↔ MustAgree DD t q.
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros θ Γ' q.
    assert (IHk : ∀ i k, ks !! i = Some k → ∀ θ' Γ'' q', MustAgree DD (stree θ' Γ'' k) q' ↔ MustAgree DD k q').
    { intros i k Hk. rewrite Forall_forall in IH. apply IH. by eapply elem_of_list_lookup_2. }
    rewrite stree_node.
    assert (Hm : ∀ i, (∃ M, List.map (MustAgree DD)
                         (imap (λ i k, stree (schild θ Γ' lab i).1 (schild θ Γ' lab i).2 k) ks) !! i = Some M ∧ M q) ↔
                      (∃ M, List.map (MustAgree DD) ks !! i = Some M ∧ M q)).
    { intros i. rewrite !map_fmap_list, !list_lookup_fmap, list_lookup_imap. destruct (ks !! i) as [k|] eqn:Ek; simpl.
      - split; intros (M & [= <-] & HM); eexists; (split; [done|]); by apply (IHk i k Ek) in HM || apply (IHk i k Ek).
      - split; by intros (M & [=] & _). }
    assert (HW : ∀ i k', imap (λ i k, stree (schild θ Γ' lab i).1 (schild θ Γ' lab i).2 k) ks !! i = Some k' →
                   ∃ k, ks !! i = Some k ∧ (W DD k' q ↔ W DD k q)).
    { intros i k' Hk'. rewrite list_lookup_imap in Hk'. destruct (ks !! i) as [k|] eqn:Ek; [|done].
      injection Hk' as <-. exists k. split; [done|]. apply W_stree. }
    assert (HW' : ∀ i k, ks !! i = Some k →
                   imap (λ i k, stree (schild θ Γ' lab i).1 (schild θ Γ' lab i).2 k) ks !! i =
                     Some (stree (schild θ Γ' lab i).1 (schild θ Γ' lab i).2 k)).
    { intros i k Hk. by rewrite list_lookup_imap, Hk. }
    assert (Hasym : Asym DD (imap (λ i k, stree (schild θ Γ' lab i).1 (schild θ Γ' lab i).2 k) ks) q ↔ Asym DD ks q).
    { unfold Asym. split; intros [(i & k & Hi & Hk & Hw) Hn].
      - destruct (HW i k Hk) as (k0 & Hk0 & HWk). split; [exists i, k0; split_and!; [done|done|by apply HWk]|].
        intros Hall. apply Hn. intros i' k' Hi' Hk'. destruct (HW i' k' Hk') as (k1 & Hk1 & HWk1). apply HWk1.
        by apply (Hall i' k1).
      - split; [exists i, (stree (schild θ Γ' lab i).1 (schild θ Γ' lab i).2 k); split_and!; [done|by apply HW'|by apply W_stree]|].
        intros Hall. apply Hn. intros i' k' Hi' Hk'. apply (W_stree _ (schild θ Γ' lab i').1 (schild θ Γ' lab i').2).
        apply (Hall i'); [done|]. by apply HW'. }
    assert (H0 : (∃ k0, imap (λ i k, stree (schild θ Γ' lab i).1 (schild θ Γ' lab i).2 k) ks !! 0 = Some k0 ∧ ¬ W DD k0 q) ↔
                 (∃ k0, ks !! 0 = Some k0 ∧ ¬ W DD k0 q)).
    { split.
      - intros (k' & Hk' & Hn). destruct (HW 0 k' Hk') as (k & Hk & HWk). exists k. split; [done|]. by rewrite <-HWk.
      - intros (k & Hk & Hn). eexists. split; [by apply HW'|]. by rewrite W_stree. }
    assert (Hcase : (∃ i M, 1 ≤ i ∧ List.map (MustAgree DD)
                       (imap (λ i k, stree (schild θ Γ' lab i).1 (schild θ Γ' lab i).2 k) ks) !! i = Some M ∧ M q) ↔
                    (∃ i M, 1 ≤ i ∧ List.map (MustAgree DD) ks !! i = Some M ∧ M q)).
    { split; intros (i & M & Hi & HM & Hq).
      - destruct (proj1 (Hm i) (ex_intro _ M (conj HM Hq))) as (M' & ? & ?). by exists i, M'.
      - destruct (proj2 (Hm i) (ex_intro _ M (conj HM Hq))) as (M' & ? & ?). by exists i, M'. }
    cbn [MustAgree]. destruct (rule_name_slab θ Γ' lab) as [Heq|[H1 H2]].
    - rewrite Heq. destruct (rule_name (lrule lab)); try done;
        first [ apply OwnRead_slab
              | by rewrite !Hm, H0
              | by rewrite OwnRead_slab, !Hm, OwnWrite_slab
              | by rewrite !Hm, letregion_of_slab
              | by rewrite Hcase, Hasym
              | by rewrite !Hm ].
    - by rewrite H1, H2.
  Qed.
End traces.

(** ** Free variables are typed *)

Definition FVT (J : Judg) : Prop :=
  match J with
  | JExp (MkEJ _ (MkTyCtx Γ _ _) _ e _ _) => ∀ z, FreeIn (NVar z) e → is_Some (Γ !! z)
  | JPat (MkPJ _ _ (MkTyCtx Γ _ _) _ p _ _) => ∀ z, FreeInPat (NVar z) p → is_Some (Γ !! z)
  | _ => True
  end.

Lemma FVT_ExpPrem Θ Γ Σ C PA PN PU e t PO c :
  ExpPrem Θ (eq (MkTyCtx Γ Σ C)) PA PN PU e t PO c → FVT c → ∀ z, FreeIn (NVar z) e → is_Some (Γ !! z).
Proof.
  destruct c as [[Θc Gc [Ac Nc Uc] ec tc Oc]| | |]; simpl; try done.
  intros (-> & <- & _ & _ & _ & -> & -> & _) H. exact H.
Qed.

Lemma FVT_PatPrem Θ s Γ Σ C PA PN PU p t PO c :
  PatPrem Θ s (eq (MkTyCtx Γ Σ C)) PA PN PU p t PO c → FVT c → ∀ z, FreeInPat (NVar z) p → is_Some (Γ !! z).
Proof.
  destruct c as [|[Θc sc Gc [Ac Nc Uc] pc tc Oc]| |]; simpl; try done.
  intros (-> & -> & <- & _ & _ & _ & -> & -> & _) H. exact H.
Qed.

Section fv.
  Context (DD : Decls) (FD : list FunDecl).

  Theorem fv_typed t : TValid DD FD t → FVT (tconcl t).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv.
    assert (IHk : ∀ i k, ks !! i = Some k → FVT (tconcl k)).
    { intros i k Hk. rewrite Forall_forall in IH. apply IH; [by eapply elem_of_list_lookup_2|by eapply TValid_child]. }
    destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - destruct j as [Θ [Γ Σ C] Ω e t Ω']. apply adequacy_Var in Hv as [Hr _]. destruct e as [[x|l]| | | | | |]; try done.
      destruct Hr as (Hx & _). simpl. intros z Hz. apply elem_of_list_singleton in Hz. injection Hz as ->. by eexists.
    - destruct j as [Θ [Γ Σ C] Ω e t Ω']. apply adequacy_ConcLoc in Hv as [Hr _]. destruct e as [[x|l]| | | | | |]; try done.
      simpl. intros z Hz. by apply loc_names_no_var in Hz.
    - destruct Hs as (ts & xs & ef & Θ & [Γ Σ C] & Ω & fn & locs & args & t & Ω' & ->).
      apply adequacy_App in Hv as (_ & Hlen & Hks). simpl. intros z [Hz|Hz]; [by apply locs_names_no_var in Hz|].
      apply elem_of_mjoin_fmap in Hz as (v & Hv & Hz). apply elem_of_list_lookup_1 in Hv as [i Hi].
      destruct (lookup_lt_is_Some_2 ks i) as [k Hk]; [rewrite Hlen; by eapply lookup_lt_Some|].
      destruct (Hks i v k Hi Hk) as (_ & a & l' & _ & _ & Hp). exact (FVT_ExpPrem _ _ _ _ _ _ _ _ _ _ _ Hp (IHk i k Hk) z Hz).
    - destruct Hs as (τs & Ls & Ls' & Θ & [Γ Σ C] & Ω & K & l & args & t & Ω' & ->).
      apply adequacy_Data in Hv as (_ & Hlen & Hks). simpl. intros z [Hz|Hz]; [by apply loc_names_no_var in Hz|].
      apply elem_of_mjoin_fmap in Hz as (v & Hv & Hz). apply elem_of_list_lookup_1 in Hv as [i Hi].
      destruct (lookup_lt_is_Some_2 ks i) as [k Hk]; [rewrite Hlen; by eapply lookup_lt_Some|].
      destruct (Hks i v k Hi Hk) as (_ & H1 & H2).
      destruct (decide (i < num_factored τs (lty_ty t))) as [Hlt|Hge].
      + destruct (H1 Hlt) as (τj & _ & Hp). exact (FVT_ExpPrem _ _ _ _ _ _ _ _ _ _ _ Hp (IHk i k Hk) z Hz).
      + destruct (H2 ltac:(lia)) as (a & _ & Hp). exact (FVT_ExpPrem _ _ _ _ _ _ _ _ _ _ _ Hp (IHk i k Hk) z Hz).
    - destruct Hs as (mid & Θ & Γ & Σ & C & Ω & x & t1 & e1 & e2 & t & Ω' & ->).
      apply adequacy_Let in Hv as (k0 & k1 & -> & _ & _ & H0 & H1). simpl. intros z [Hz|[Hz|[Hz Hne]]].
      + by apply lty_names_no_var in Hz.
      + exact (FVT_ExpPrem _ _ _ _ _ _ _ _ _ _ _ H0 (IHk 0 k0 eq_refl) z Hz).
      + destruct (FVT_ExpPrem _ _ _ _ _ _ _ _ _ _ _ H1 (IHk 1 k1 eq_refl) z Hz) as [s Hs'].
        rewrite lookup_insert_ne in Hs' by congruence. by eexists.
    - destruct Hs as (Θ & s0 & Γ & Σ & C & Ω & K & bs & e & t & Ω' & ->).
      apply adequacy_Pattern in Hv as (_ & k & -> & _ & Hp). simpl. intros z [(b & _ & Hb)|[Hz Hb]]; [discriminate|].
      destruct (FVT_ExpPrem _ _ _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl) z Hz) as [s Hs'].
      rewrite lookup_bind_vars_notin in Hs'; [by eexists|]. intros Hin. apply elem_of_list_fmap in Hin as (b & -> & Hb').
      by destruct (Hb b Hb') as [Hn _].
    - destruct Hs as (s0 & Θ & [Γ Σ C] & Ω & v & pats & t & Ω' & ->).
      apply adequacy_Case in Hv as (_ & Hlen & (k0 & Hk0 & _ & Hp0) & Hks). simpl. intros z Hz.
      apply FreeIn_case_inv in Hz as [Hz|(i & p & Hp & Hz)].
      + exact (FVT_ExpPrem _ _ _ _ _ _ _ (EVal v) _ _ _ Hp0 (IHk 0 k0 Hk0) z Hz).
      + destruct (lookup_lt_is_Some_2 ks (S i)) as [k Hk]; [rewrite Hlen; apply lookup_lt_Some in Hp; lia|].
        destruct (Hks i p k Hp Hk) as (_ & Hpp). exact (FVT_PatPrem _ _ _ _ _ _ _ _ _ _ _ _ Hpp (IHk _ k Hk) z Hz).
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & R & τ & e & t & Ω' & ->).
      apply adequacy_Start in Hv as (_ & k & -> & _ & Hp). simpl. intros z [Hz|[Hz|[Hz _]]]; [done|first [by apply locexpr_names_no_var in Hz|unfold lty_names, loc_names, pos_names in Hz; set_solver]|].
      exact (FVT_ExpPrem _ _ _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl) z Hz).
    - destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l & l' & K & e & t & Ω' & ->).
      apply adequacy_Tags in Hv as (_ & k & -> & _ & Hp). simpl. intros z [Hz|[Hz|[Hz _]]]; [done|first [by apply locexpr_names_no_var in Hz|unfold lty_names, loc_names, pos_names in Hz; set_solver]|].
      exact (FVT_ExpPrem _ _ _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl) z Hz).
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & l' & K & jj & t0 & e & t & Ω' & ->).
      apply adequacy_Field in Hv as (_ & k & -> & _ & Hp). simpl. intros z [Hz|[Hz|[Hz _]]]; [done|first [by apply locexpr_names_no_var in Hz|unfold lty_names, loc_names, pos_names in Hz; set_solver]|].
      exact (FVT_ExpPrem _ _ _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl) z Hz).
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & t' & e & t & Ω' & ->).
      apply adequacy_After in Hv as (_ & k & -> & _ & Hp). simpl. intros z [Hz|[Hz|[Hz _]]]; [done|first [by apply locexpr_names_no_var in Hz|unfold lty_names, loc_names, pos_names in Hz; set_solver]|].
      exact (FVT_ExpPrem _ _ _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl) z Hz).
    - destruct Hs as (A2 & U2 & Θ & [Γ Σ C] & A & N & U & R & τa & e & t & Ω' & ->).
      apply adequacy_LetRegion in Hv as (_ & k & -> & _ & Hp). simpl. intros z [Hz _].
      exact (FVT_ExpPrem _ _ _ _ _ _ _ _ _ _ _ Hp (IHk 0 k eq_refl) z Hz).
    - by destruct Hs as (Nb & Θ & fd & ->).
    - by destruct Hs as (R & L & Θ & P & t & Ω' & ->).
  Qed.
End fv.

(** ** The general theorem, at a root *)

(** Simultaneous typed value substitution. At a valid tree concluding
    [Θ; Γ, Σ, C; Ω ⊢ e : τ̂ ⊣ Ω'], a map [θ] and a target environment
    [Γ'] related to [Γ] on [e]'s free variables ([SubRel]), located in
    [Σ] ([LocsIn]), and capture-free under [e]'s binders ([VCap]): the
    substituted tree is valid and concludes the same judgment at [Γ'] and
    [vsub θ e]; it is clause-complete if the original is; its addresses,
    roles, traces and [MustAgree] are the original's. *)
Theorem sim_subst DD FD t Θ Γ Σ C Ω e τ Ω' θ Γ' :
  TValid DD FD t → tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω e τ Ω') →
  SubRel θ (λ z, FreeIn (NVar z) e) Γ Γ' → LocsIn Γ' Σ → VCap θ e →
  TValid DD FD (stree θ Γ' t) ∧
  tconcl (stree θ Γ' t) = JExp (MkEJ Θ (MkTyCtx Γ' Σ C) Ω (vsub θ e) τ Ω') ∧
  (ClauseComplete t → ClauseComplete (stree θ Γ' t)) ∧
  (∀ p, (IsNode (stree θ Γ' t) p ↔ IsNode t p) ∧ role_at (stree θ Γ' t) p = role_at t p) ∧
  (∀ tr, IsTrace DD (stree θ Γ' t) tr ↔ IsTrace DD t tr) ∧ (∀ q, MustAgree DD (stree θ Γ' t) q ↔ MustAgree DD t q).
Proof.
  intros Hv Hc HS HL Hcap. split_and!.
  - apply TValid_stree; [done|]. rewrite Hc. simpl. by split_and!.
  - by rewrite tconcl_stree, Hc.
  - apply ClauseComplete_stree.
  - intros p. split; [apply IsNode_stree|apply role_at_stree].
  - intros tr. apply IsTrace_stree.
  - intros q. apply MustAgree_stree.
Qed.

(** ** A sufficient condition for [VCap] *)

(** No variable binder of [e] is a variable [θ] substitutes for anything. *)
Definition BindersAvoid (θ : gmap Var Val) (e : Expr) : Prop :=
  ∀ x z y, NVar x ∈ expr_binders e → θ !! z = Some (VVar y) → y ≠ x.

Lemma lookup_delete_Some_inv (θ : gmap Var Val) x z v : delete x θ !! z = Some v → θ !! z = Some v.
Proof. intros H. apply lookup_delete_Some in H as [_ H]. done. Qed.

Lemma lookup_foldr_delete_Some_inv (θ : gmap Var Val) xs z v : foldr delete θ xs !! z = Some v → θ !! z = Some v.
Proof. rewrite lookup_foldr_delete. by case_decide. Qed.

Theorem VCap_of_avoid :
  (∀ e θ, BindersAvoid θ e → VCap θ e) ∧
  (∀ p θ, (∀ x z y, NVar x ∈ pat_binders_names p → θ !! z = Some (VVar y) → y ≠ x) → VCapPat θ p).
Proof.
  apply (Expr_mutind (λ e, ∀ θ, BindersAvoid θ e → VCap θ e)
    (λ p, ∀ θ, (∀ x z y, NVar x ∈ pat_binders_names p → θ !! z = Some (VVar y) → y ≠ x) → VCapPat θ p));
    unfold BindersAvoid; simpl; try done.
  - intros x t e1 e2 IH1 IH2 θ H. split_and!.
    + apply IH1. intros x' z y Hx Hz. apply (H x' z y); [set_solver|done].
    + apply IH2. intros x' z y Hx Hz. apply (H x' z y); [set_solver|by eapply lookup_delete_Some_inv].
    + intros z y _ _ Hz Hy. apply elem_of_list_singleton in Hy. subst y. by apply (H x z x); [left|done|].
  - intros l le e IH θ H. apply IH. intros x z y Hx Hz. apply (H x z y); [set_solver|done].
  - intros R τ e IH θ H. apply IH. intros x z y Hx Hz. apply (H x z y); [set_solver|done].
  - intros v pats IH θ H. induction IH as [|p ps Hp _ IHps]; [done|]. split.
    + apply Hp. intros x z y Hx Hz. apply (H x z y); [simpl; set_solver|done].
    + apply IHps. intros x z y Hx Hz. apply (H x z y); [simpl in *; set_solver|done].
  - intros K bs e IH θ H. split.
    + apply IH. intros x z y Hx Hz. apply (H x z y); [set_solver|by eapply lookup_foldr_delete_Some_inv].
    + intros z y _ _ Hz Hy. apply elem_of_list_fmap in Hy as (b & Hyb & Hb). apply (H y z y); [|done|done].
      apply elem_of_app. left. apply elem_of_mjoin_fmap. exists b. split; [done|]. rewrite Hyb. by left.
Qed.
