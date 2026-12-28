(** * The parameter-only component carries the result-region image
      (lem:sigma-split, item ss:carry, the [σ_par] step)

    At a call [f [locs] args] of a scheme [ts], [σ = dapp_sigma ts locs]
    factors as [σ_par ∘ σ_out] ([SoCal.Results.CallSplit]). Item ss:carry
    is conditional on lem:subst-loc having carried the freshened body's
    derivation by [σ_out]; that derivation, [D₂], is a hypothesis here as
    it is of Lean's [ap_stage_par] and [lem_sigma_split_carry]. This file
    proves the remaining step: [σ_par], a relocation that need not be
    injective, carries [D₂] ([sigma_par_carry]), by the typing transport
    of [SoCal.Results.Relocate].

    The transport's contract at [D₂]'s root, sorted by what supplies it:
    - from the call's type agreement: [RelTy] at [Θ] ([par_RelTy]), from
      the argument premises' located types and the scheme agreement of
      region adequacy ([call_root_agree]), both hypotheses as item
      ss:carry is conditional on them ([app_args_TyAt] reads the first off
      a valid T-App node);
    - from scheme formation and the call's separation ([call_separation]):
      the [σ_out] image of T-FunctionDef's inputs is fixed by [σ_par]
      ([image_RelIn]): its pending set stands on the
      output atom at the output region, neither moved; its consumable set
      is empty; its allocation environment is keyed at the output region
      with families on the output atom; its complete-location set stands
      on scheme atoms or the output atom, none bound by the body;
    - from the freshened body's syntax and the supply's freshness: the
      binder conditions ([RelSubj], [hLP], [hfr], [RelBound]), here from a
      set [P] of atoms holding the body's binder atoms, disjoint from the
      scheme's and the actual locations' atoms, with the body's bound
      regions neither scheme regions nor actual regions;
      [sigma_par_carry_call] discharges them from Freshen and the supply's
      transition freshness.
    The composite is [σ]'s own action on the body's term, variable
    environment, complete-location set and result
    ([sigma_par_carry_call_core], [sigma_par_carry_call], by the factorization of
    [SoCal.Results.CallSplit]). No distinctness of the actual locations or
    regions, and no disjointness of target prefixes, is assumed. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Syntax Results.Syntax Names Results.Names Envs Results.Envs
  Traversal Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent Results.AllocDomain
  Subst Results.Subst LocAction Results.LocAction Rename Results.Rename Prepare Results.Prepare Admission
  CallSplit Results.CallSplit Results.CallCensus Relocate Results.Relocate.

(** The moved sets are decidable. *)
Lemma par_MA_dec σ a : Decision (par_MA σ a).
Proof. unfold par_MA. apply _. Qed.
Lemma par_MR_dec σ R r : Decision (par_MR σ R r).
Proof. unfold par_MR. apply _. Qed.

(** ** Type preservation for [σ_par] *)

(** At each root of [σ] off the result region the target position has
    the root region's type: then [σ_par]'s position map keeps positional
    types. *)
Lemma par_RelTy DD Θ σ R :
  (∀ i L r t, ls_roots σ !! i = Some (L, r) → ls_targets σ !! i = Some t → r ≠ R →
     ∃ τr τ', Θ !! r = Some τr ∧ Θ !! pos_region (loc_pos t) = Some τ' ∧ TypeAt DD τ' (pos_path (loc_pos t)) τr) →
  RelTy DD (par_pos σ R) Θ.
Proof.
  intros Hag ρ τR τ Hρ Hτ. unfold par_pos. destruct (ls_pos σ (pos_region ρ)) as [ρ'|] eqn:E; [|by exists τR].
  destruct (decide (pos_region ρ = R)) as [He|Hne]; [by exists τR|].
  apply ls_pos_Some in E as (i & L & t & Hr & Ht & ->).
  destruct (Hag i L _ t Hr Ht Hne) as (τr & τ' & H1 & H2 & H3). rewrite Hρ in H1. injection H1 as <-.
  exists τ'. simpl. split; [done|]. by eapply TypeAt_app.
Qed.

(** A value judgment's located type is the type at its location. *)
Lemma val_TyAt DD FD k Θ G Ω v t Ω' :
  TValid DD FD k → tconcl k = JExp (MkEJ Θ G Ω (EVal v) t Ω') → TyAt DD Θ (loc_pos (lty_loc t)) (lty_ty t).
Proof.
  destruct k as [lab ks]. intros Hv Hc. unfold tconcl in Hc. simpl in Hc.
  destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|Hs]].
  - simpl in Hc. injection Hc as ->. apply adequacy_Var in Hv as [Hr _]. destruct G as [Γ Σ C]. simpl in Hr.
    destruct v as [x|l]; [|done]. by destruct Hr as (_ & _ & HT & _).
  - simpl in Hc. injection Hc as ->. apply adequacy_ConcLoc in Hv as [Hr _]. destruct G as [Γ Σ C]. simpl in Hr.
    destruct v as [x|l]; [done|]. destruct Hr as (<- & _ & HT & _). done.
  - exfalso. repeat destruct Hs as [Hs|Hs]; repeat match goal with H : ∃ _, _ |- _ => destruct H as [? H] end;
      subst; simpl in Hc; congruence.
Qed.

(** The call's argument premises: each actual location carries its
    parameter's type. *)
Lemma app_args_TyAt DD FD ts xs ef Θ G Ω fn locs args t Ω' ks :
  TValid DD FD (RNode (MkTLabel (RApp ts xs ef) (JExp (MkEJ Θ G Ω (EApp fn locs args) t Ω'))) ks) →
  ∀ i a l, sch_args ts !! i = Some a → locs !! i = Some l → TyAt DD Θ (loc_pos l) (lty_ty a).
Proof.
  intros Hv i a l Ha Hl. apply adequacy_App in Hv as (Hr & Hlen & Hks).
  destruct G as [Γ Σ C], Ω as [A N U], Ω' as [A' N' U']. simpl in Hr. destruct Hr as (_ & _ & Hla & _).
  destruct (lookup_lt_is_Some_2 args i) as [v Hv0]; [rewrite Hla; by eapply lookup_lt_Some|].
  destruct (lookup_lt_is_Some_2 ks i) as [k Hk]; [rewrite Hlen; by eapply lookup_lt_Some|].
  destruct (Hks i v k Hv0 Hk) as (Hvk & a' & l' & Ha' & Hl' & Hp).
  rewrite Ha in Ha'. injection Ha' as <-. rewrite Hl in Hl'. injection Hl' as <-.
  apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & O0 & Hc & _).
  exact (val_TyAt DD FD k _ _ _ v _ _ Hvk Hc).
Qed.

(** The per-root agreement, from the argument premises and the scheme
    agreement [Θ(R_ι) = τ_ι] of region adequacy. The result root is the
    one root at the result region and is not asked. *)
Lemma call_root_agree DD Θ ts locs :
  SchemeForm ts →
  (∀ i a l, sch_args ts !! i = Some a → locs !! i = Some l → TyAt DD Θ (loc_pos l) (lty_ty a)) →
  (∀ a, a ∈ sch_args ts → Θ !! pos_region (loc_pos (lty_loc a)) = Some (lty_ty a)) →
  ∀ i L r t, ls_roots (dapp_sigma ts locs) !! i = Some (L, r) → ls_targets (dapp_sigma ts locs) !! i = Some t →
    r ≠ res_region ts →
    ∃ τr τ', Θ !! r = Some τr ∧ Θ !! pos_region (loc_pos t) = Some τ' ∧ TypeAt DD τ' (pos_path (loc_pos t)) τr.
Proof.
  intros (Hql & Hargs & (qn & Hqn & Hres)) Hty Hag i L r t Hq Ht Hne. simpl in Hq, Ht.
  assert (Hi : i < length (sch_args ts)).
  { pose proof (lookup_lt_Some _ _ _ Hq) as Hi. destruct (decide (i = length (sch_args ts))) as [->|Hi']; [|lia].
    rewrite Hqn in Hq. injection Hq as Hq. subst qn. exfalso. apply Hne. by rewrite Hres. }
  destruct (lookup_lt_is_Some_2 _ _ Hi) as [a Ha].
  destruct (Hargs i a Ha) as (q & Hq' & Hloc). rewrite Hq in Hq'. injection Hq' as <-.
  destruct (Hty i a t Ha Ht) as (τ' & H1 & H2).
  exists (lty_ty a), τ'. split_and!; [|done|done].
  rewrite <-(Hag a (elem_of_list_lookup_2 _ _ _ Ha)), Hloc. done.
Qed.

(** ** The result-region image of T-FunctionDef's inputs *)

Section image.
  Context (DD : Decls) (Θ : Theta) (ts : Scheme) (locs : list Loc) (lout : Loc).
  Notation σ := (dapp_sigma ts locs).
  Notation L := (res_atom ts).
  Notation R := (res_region ts).
  Notation L' := (loc_atom lout).
  Notation R' := (pos_region (loc_pos lout)).
  Notation π := (pos_path (loc_pos lout)).
  Notation par := (par_loc σ R R').
  Notation g := (par_pos σ R).
  Notation MA := (par_MA σ).
  Notation TA := (par_TA σ).
  Notation MR := (par_MR σ R).
  Notation lso := (ls_loc (sl_sigma L R L' R' π)).
  Context (HSF : SchemeForm ts) (HR'q : R' ∉ (sch_quant ts).*2) (HL'q : L' ∉ (sch_quant ts).*1).

  Lemma res_quant : (L, R) ∈ sch_quant ts.
  Proof.
    destruct HSF as (_ & _ & (q & Hq & Hres)). rewrite Hres. simpl. destruct q as [a r]. simpl.
    by eapply elem_of_list_lookup_2.
  Qed.

  Lemma out_none : ls_pos σ R' = None.
  Proof. apply ls_pos_None. intros q Hq He. apply HR'q. apply elem_of_list_fmap. by exists q. Qed.

  Lemma res_ne_out : R ≠ R'.
  Proof. intros He. apply HR'q. rewrite <-He. apply elem_of_list_fmap. exists (L, R). split; [done|apply res_quant]. Qed.

  Lemma par_reloc : IsRelocation par g MA TA MR.
  Proof. apply par_relocation, out_none. Qed.

  Lemma out_fixed l : loc_atom l = L' → pos_region (loc_pos l) = R' → Fixed MA MR l.
  Proof.
    intros Ha Hr. split; rewrite ?Ha, ?Hr; [done|]. intros [[ρ Hρ] _]. by rewrite out_none in Hρ.
  Qed.

  (** [σ_out]'s image of a location at the result region stands at the
      output region; elsewhere it is the location. *)
  Lemma lso_cases l : (pos_region (loc_pos l) = R ∧ pos_region (loc_pos (lso l)) = R' ∧
      loc_atom (lso l) = if decide (loc_atom l = L) then L' else loc_atom l) ∨
    (pos_region (loc_pos l) ≠ R ∧ lso l = l).
  Proof.
    destruct (decide (pos_region (loc_pos l) = R)) as [He|Hne]; [left|right; split; [done|by apply lsl_other]].
    rewrite (lsl_pos L R L' R' π), (lsl_atom L R L' R' π). unfold sl_pos, sl_atom. rewrite !decide_True by done.
    split_and!; [done|done|]. destruct (decide (loc_atom l = L)) as [->|Hn].
    - by rewrite decide_True.
    - rewrite decide_False; [done|]. by intros [_ ?].
  Qed.

  Context (P : Atom → Prop) (HPq : ∀ a, P a → a ∉ (sch_quant ts).*1) (HPL' : ¬ P L').
  Context (LetA PatA : Atom → Prop) (HLetP : ∀ a, LetA a → P a) (HPatP : ∀ a, PatA a → P a).

  Lemma image_RelIn fd A0 N0 :
    fd_scheme fd = ts → StartedOnly DD Θ R L A0 → SeedSet DD Θ R L N0 →
    RelIn MA MR LetA PatA (sl_tyctx L R L' R' π (fun_ctx fd)) (sl_alctx L R L' R' π (MkAlCtx A0 N0 ∅)).
  Proof.
    intros Hfd (τR & HΘR & HA0) HN0. split; simpl.
    - intros l (x & -> & Hx)%elem_of_map. apply HN0 in Hx as (π0 & _ & ->).
      destruct (lso_cases (MkLoc L (MkPos R π0))) as [(_ & Hr & Ha)|[Hne _]]; [|by destruct Hne].
      simpl in Ha. rewrite decide_True in Ha by done. split; [by apply out_fixed|]. rewrite Ha. intros Hp.
      by apply HPL', HPatP.
    - intros l (x & -> & Hx)%elem_of_map. by apply elem_of_empty in Hx.
    - intros r st Hst. unfold sl_aenv in Hst. apply lookup_insert_Some in Hst as [[<- <-]|[Hne Hst]].
      + split; [intros [[ρ Hρ] _]; by rewrite out_none in Hρ|]. intros h q a [= <-] Hh. unfold sl_tgt in Hh.
        destruct (strip_prefix π q) as [q0|].
        * specialize (HA0 R). rewrite lookup_singleton in HA0. destruct (A0 !! R) as [[|f0]|] eqn:E; try done.
          simpl in HA0. apply fmap_Some in Hh as (b & Hb & ->). rewrite HA0 in Hb. apply fam_const_Some in Hb as [-> _].
          unfold sl_atom. rewrite decide_True by done. done.
        * specialize (HA0 R'). rewrite lookup_singleton_ne in HA0 by apply res_ne_out.
          destruct (A0 !! R') as [[|f0]|]; done.
      + apply lookup_delete_Some in Hst as [HnR Hst]. specialize (HA0 r). rewrite lookup_singleton_ne in HA0 by done.
        by rewrite Hst in HA0.
    - intros l (x & -> & Hx)%elem_of_map HL. apply HLetP in HL. exfalso.
      rewrite Hfd in Hx. apply elem_of_list_to_set, elem_of_list_fmap in Hx as (a & -> & Ha).
      destruct HSF as (_ & Hargs & _). apply elem_of_list_lookup_1 in Ha as (i & Ha).
      destruct (Hargs i a Ha) as (q & Hq & Hloc). rewrite Hloc in HL.
      destruct (lso_cases (loc_root q.1 q.2)) as [(_ & _ & Hat)|[_ Heq]].
      + rewrite Hat in HL. destruct (decide _); [by apply HPL'|]. apply (HPq _ HL). simpl.
        apply elem_of_list_fmap. exists q. split; [done|by eapply elem_of_list_lookup_2].
      + rewrite Heq in HL. apply (HPq _ HL). simpl. apply elem_of_list_fmap. exists q. split; [done|].
        by eapply elem_of_list_lookup_2.
  Qed.
End image.

(** ** [σ_par] carries [σ_out]'s image *)

Section carry.
  Context (DD : Decls) (FD : list FunDecl) (Θ : Theta) (ts : Scheme) (locs : list Loc) (lout : Loc).
  Notation σ := (dapp_sigma ts locs).
  Notation L := (res_atom ts).
  Notation R := (res_region ts).
  Notation L' := (loc_atom lout).
  Notation R' := (pos_region (loc_pos lout)).
  Notation π := (pos_path (loc_pos lout)).
  Notation so := (sl_sigma L R L' R' π).
  Notation par := (par_loc σ R R').
  Notation g := (par_pos σ R).
  Notation MA := (par_MA σ).
  Notation TA := (par_TA σ).
  Notation MR := (par_MR σ R).

  (** Item ss:carry's [σ_par] step. [D₂] is lem:subst-loc's result at
      [σ_out]: the freshened body [e₀]'s derivation at the [σ_out] images of
      T-FunctionDef's components. The binder conditions are stated of a set
      [P] of atoms holding [e₀]'s [letloc]- and clause-bound atoms. *)
  Theorem sigma_par_carry fd e0 A0 N0 Ω' D2 (P : Atom → Prop) :
    SchemeForm ts → R' ∉ (sch_quant ts).*2 → L' ∉ (sch_quant ts).*1 → lout ∈ locs →
    (∀ i L0 r t, ls_roots σ !! i = Some (L0, r) → ls_targets σ !! i = Some t → r ≠ R →
       ∃ τr τ', Θ !! r = Some τr ∧ Θ !! pos_region (loc_pos t) = Some τ' ∧ TypeAt DD τ' (pos_path (loc_pos t)) τr) →
    (∀ a, a ∈ ll_atoms e0 ++ pb_atoms e0 → P a) → NoDup (ll_atoms e0 ++ pb_atoms e0) →
    (∀ a, P a → a ∉ (sch_quant ts).*1) → (∀ a, P a → ∀ t, t ∈ locs → loc_atom t ≠ a) →
    (∀ r, r ∈ region_binders e0 → r ∉ (sch_quant ts).*2 ∧ ∀ t, t ∈ locs → pos_region (loc_pos t) ≠ r) →
    fd_scheme fd = ts → StartedOnly DD Θ R L A0 → SeedSet DD Θ R L N0 →
    TValid DD FD D2 → ClauseComplete D2 →
    tconcl D2 = JExp (sl_ej L R L' R' π (MkEJ Θ (fun_ctx fd) (MkAlCtx A0 N0 ∅) e0 (sch_res ts) Ω')) →
    TValid DD FD (rl_tree par D2) ∧ ClauseComplete (rl_tree par D2) ∧
    tconcl (rl_tree par D2) =
      JExp (MkEJ Θ (rl_tyctx par (sl_tyctx L R L' R' π (fun_ctx fd))) (sl_alctx L R L' R' π (MkAlCtx A0 N0 ∅))
        (lm_expr par (ls_expr so e0)) (lm_lty par (ls_lty so (sch_res ts))) (sl_alctx L R L' R' π Ω')).
  Proof.
    intros HSF HR'q HL'q Hlo Hag HP Hnd HPq HPT Hrb Hfd HA0 HN0 Hv Hcc Hc.
    pose proof (res_quant ts HSF) as HLR.
    assert (HLq : L ∈ (sch_quant ts).*1) by (apply elem_of_list_fmap; by exists (L, R)).
    assert (HPL' : ¬ P L') by (intros HPo; by apply (HPT _ HPo lout Hlo)).
    assert (Hkeep : ∀ l, loc_atom l ≠ L → loc_atom (ls_loc so l) = loc_atom l).
    { intros l Hl. destruct (lso_cases ts lout l) as [(_ & _ & ->)|[_ ->]]; [by rewrite decide_False|done]. }
    assert (HQ : ∀ a, a ∈ ll_atoms e0 ++ pb_atoms e0 → a ≠ L) by (intros a Ha ->; by apply (HPq L (HP L Ha))).
    rewrite (proj1 (lm_expr_ls so)).
    destruct (proj1 (binders_lm (ls_loc so) (λ a, a ≠ L) Hkeep) e0 HQ) as [Hll Hpb].
    pose proof (proj1 (region_binders_lm (ls_loc so)) e0) as Hrb2.
    set (e2 := lm_expr (ls_loc so) e0) in *.
    set (LetA := λ a, a ∈ ll_atoms e2). set (PatA := λ a, a ∈ pb_atoms e2).
    assert (HLetP : ∀ a, LetA a → P a) by (intros a Ha; apply HP; unfold LetA in Ha; rewrite Hll in Ha; set_solver).
    assert (HPatP : ∀ a, PatA a → P a) by (intros a Ha; apply HP; unfold PatA in Ha; rewrite Hpb in Ha; set_solver).
    assert (hLP : ∀ a, LetA a → ¬ PatA a).
    { intros a H1 H2. unfold LetA, PatA in *. rewrite Hll in H1. rewrite Hpb in H2.
      apply NoDup_app in Hnd as (_ & Hd & _). by apply (Hd a). }
    assert (hfr : ∀ a, LetA a ∨ PatA a → ¬ MA a ∧ ¬ TA a).
    { intros a Ha. assert (Hp : P a) by (destruct Ha; [by apply HLetP|by apply HPatP]). split.
      - unfold par_MA. simpl. by apply HPq.
      - unfold par_TA. simpl. intros [H|(t & Ht & <-)]; [by apply (HPq a Hp)|by apply (HPT _ Hp t Ht)]. }
    assert (HS : RelSubj g MR LetA PatA e2).
    { split_and!; [done|done|]. intros r Hr. rewrite Hrb2 in Hr. destruct (Hrb r Hr) as [Hq Ht]. split.
      - intros [[ρ Hρ] _]. apply ls_pos_Some in Hρ as (i & L0 & t & Hr0 & _). apply Hq. simpl in Hr0.
        apply elem_of_list_fmap. exists (L0, r). split; [done|by eapply elem_of_list_lookup_2].
      - intros ρ [[ρ' Hρ'] Hne]. unfold par_pos. rewrite Hρ'. rewrite decide_False by done.
        apply ls_pos_Some in Hρ' as (i & L0 & t & _ & Ht0 & ->). simpl. apply Ht. simpl in Ht0.
        by eapply elem_of_list_lookup_2. }
    pose proof (image_RelIn DD Θ ts locs lout HSF HR'q HL'q P HPq HPL' LetA PatA HLetP HPatP fd A0 N0 Hfd HA0 HN0) as HI.
    unfold sl_ej in Hc. cbn [ej_theta ej_ty ej_in ej_e ej_t ej_out] in Hc. rewrite (proj1 (lm_expr_ls so)) in Hc.
    unfold sl_tyctx in Hc, HI.
    destruct (relocate_exp par g MA TA MR DD FD LetA PatA D2 Θ _ _ _ _ e2 _ _ (par_reloc ts locs lout HR'q)
      (par_MA_dec σ) (par_MR_dec σ R) hLP hfr Hv Hcc Hc (par_RelTy DD Θ σ R Hag) HI HS) as (Hv' & Hcc' & Hc' & _).
    split_and!; [done|done|]. rewrite Hc'. done.
  Qed.

  (** The carried result is the call's own output location. *)
  Lemma sigma_par_result :
    SchemeForm ts → L' ∉ (sch_quant ts).*1 → lm_lty par (ls_lty so (sch_res ts)) = MkLTy (lty_ty (sch_res ts)) lout.
  Proof.
    intros (_ & _ & (q & _ & Hres)) HL'q. unfold lm_lty, ls_lty. simpl. f_equal.
    assert (Hso : ls_loc so (lty_loc (sch_res ts)) = lout).
    { rewrite (lsl_sl L R L' R' π). unfold sl_loc, sl_atom, sl_pos. rewrite Hres. simpl.
      rewrite !decide_True by done. destruct lout as [a [r p]]. simpl. by rewrite app_nil_r. }
    rewrite Hso. unfold par_loc. rewrite decide_True by done. destruct lout as [a ρ]. simpl. f_equal.
    by apply ls_atom_not_root.
  Qed.
End carry.

(** ** At a call: the binder conditions from Freshen, and the composite *)

Lemma pick_fresh_fd Θc S M E r FD sup n fd :
  FreshPicks Θc S M E r FD sup → n ∈ sup → fd ∈ FD → n ∉ scheme_names (fd_scheme fd).
Proof.
  intros [_ Hpk] Hn Hfd Hs. rewrite Forall_forall in Hpk. apply (proj1 (Hpk n Hn)).
  unfold transition_names. rewrite !elem_of_app. right. right. right. apply elem_of_list_join.
  exists (fundecl_names fd). split; [|by apply elem_of_list_fmap_1]. unfold fundecl_names.
  apply elem_of_cons. right. apply elem_of_app. by left.
Qed.

Lemma pick_fresh_locs Θc S M E FD f locs vs sup n t :
  FreshPicks Θc S M E (EApp f locs vs) FD sup → n ∈ sup → t ∈ locs → n ∉ loc_names t.
Proof.
  intros [_ Hpk] Hn Ht Hs. rewrite Forall_forall in Hpk. apply (proj1 (Hpk n Hn)).
  unfold transition_names. rewrite !elem_of_app. right. right. left. apply expr_names_fill. simpl. right.
  apply elem_of_app. left. apply elem_of_list_join. exists (loc_names t). split; [done|by apply elem_of_list_fmap_1].
Qed.

Lemma quant_scheme_names ts q : q ∈ sch_quant ts → NAtom q.1 ∈ scheme_names ts ∧ NRegion q.2 ∈ scheme_names ts.
Proof.
  intros Hq. unfold scheme_names. split; apply elem_of_app; left; apply elem_of_list_join;
    exists [NAtom q.1; NRegion q.2]; (split; [set_solver|]); apply elem_of_list_fmap; by exists q.
Qed.

(** Item ss:carry's [σ_par] step at a call, under lem:sigma-split's own
    hypotheses, the call's argument premises read as located types, and
    region adequacy's scheme agreement at the parameters. [D₂] is
    lem:subst-loc's result at [σ_out] (built at a D-App step, with the
    freshened body's own derivation and lem:subst-loc's conditions, by
    [Results.CallStage.call_stage_dapp]). The
    composite is [σ]'s action on the body's term, variable environment
    and complete-location set; the result is the call's output. *)
(** The core statement, without the hypotheses [lem_sigma_split_core]
    does not use. *)
Theorem sigma_par_carry_call_core DD FD Θ Θc S M E f locs vs ts xs e Lb Rb sup e0 lout fd A0 N0 Ω' D2 :
  SinglyBoundAgainst (fill E (EApp f locs vs)) FD Lb Rb →
  FunctionLookup FD f ts xs e →
  (∀ fd', fd' ∈ FD → fd_name fd' = f → ∃ Nb ks,
     TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd'))) ks) ∧
     ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd'))) ks)) →
  FreshPicks Θc S M E (EApp f locs vs) FD sup → freshen sup e = Some e0 →
  length (sch_quant ts) = length locs →
  (∀ i k qi qk li lk, sch_quant ts !! i = Some qi → sch_quant ts !! k = Some qk →
     locs !! i = Some li → locs !! k = Some lk → qi.2 = qk.2 → loc_pos li = loc_pos lk) →
  locs !! length (sch_args ts) = Some lout →
  (∀ i a l, sch_args ts !! i = Some a → locs !! i = Some l → TyAt DD Θ (loc_pos l) (lty_ty a)) →
  (∀ a, a ∈ sch_args ts → Θ !! pos_region (loc_pos (lty_loc a)) = Some (lty_ty a)) →
  fd ∈ FD → fd_name fd = f →
  StartedOnly DD Θ (res_region ts) (res_atom ts) A0 → SeedSet DD Θ (res_region ts) (res_atom ts) N0 →
  let σ := dapp_sigma ts locs in
  let L' := loc_atom lout in let R' := pos_region (loc_pos lout) in let π := pos_path (loc_pos lout) in
  let par := par_loc σ (res_region ts) R' in
  TValid DD FD D2 → ClauseComplete D2 →
  tconcl D2 = JExp (sl_ej (res_atom ts) (res_region ts) L' R' π
    (MkEJ Θ (fun_ctx fd) (MkAlCtx A0 N0 ∅) e0 (sch_res ts) Ω')) →
  TValid DD FD (rl_tree par D2) ∧ ClauseComplete (rl_tree par D2) ∧
  tconcl (rl_tree par D2) =
    JExp (MkEJ Θ (MkTyCtx (ls_lty σ <$> tc_G (fun_ctx fd)) (set_map (ls_loc σ) (tc_S (fun_ctx fd)))
                   (sl_cenv (res_atom ts) (res_region ts) L' R' π ∅))
      (sl_alctx (res_atom ts) (res_region ts) L' R' π (MkAlCtx A0 N0 ∅))
      (ls_expr σ e0) (MkLTy (lty_ty (sch_res ts)) lout) (sl_alctx (res_atom ts) (res_region ts) L' R' π Ω')).
Proof.
  intros Hsb Hfun Hok Hpk Hfr Hlen Hcons Hlo Hty Hag Hfd Hname HA0 HN0 σ L' R' π par Hv Hcc Hc.
  subst σ L' R' π par.
  pose proof Hfun as (fd0 & Hfd0 & Hname0 & Hts & Hxs & Hbody & Huniq).
  pose proof (Huniq fd Hfd Hname) as Heq. subst fd0 ts xs e.
  destruct (Hok fd Hfd Hname) as (Nb & ks & Hvf & _).
  apply adequacy_FunDef in Hvf as (Hr & _). destruct Hr as (HSF & _ & Hndq & _).
  assert (Hlout : lout ∈ locs) by (by eapply elem_of_list_lookup_2).
  destruct (proj1 (elem_of_list_lookup _ _) Hfd) as (i & Hi).
  destruct (call_separation FD E f locs vs Lb Rb Θc S M sup i fd lout Hsb Hi Hpk Hlout) as (HR'q & HL'q & HR's & _).
  destruct (lem_sigma_split_core DD FD Θ Θc S M E f locs vs (fd_scheme fd) (fd_params fd) (fd_body fd) Lb Rb sup e0 lout
    Hsb Hfun Hok Hpk Hfr Hlen Hcons Hlo) as (_ & Hcen & _).
  assert (Hwf : LSWF (dapp_sigma (fd_scheme fd) locs)) by (by apply dapp_sigma_wf).
  pose proof HSF as (Hql & Hargs & (q & Hq & Hres)).
  assert (HqLR : q = (res_atom (fd_scheme fd), res_region (fd_scheme fd))) by (rewrite Hres; by destruct q).
  rewrite HqLR in Hq.
  destruct (call_split_hyps (fd_scheme fd) locs _ _ lout Hwf Hq Hlo HR'q HL'q) as (HtpR & HaR & HR'nd & HL'nr).
  assert (Hargq : ∀ a, a ∈ sch_args (fd_scheme fd) → pos_region (loc_pos (lty_loc a)) ≠ pos_region (loc_pos lout)).
  { intros a (j & Ha)%elem_of_list_lookup_1 He. destruct (Hargs j a Ha) as (qa & Hqa & Hl). rewrite Hl in He.
    apply HR'q. rewrite <-He. apply elem_of_list_fmap. exists qa. split; [done|by eapply elem_of_list_lookup_2]. }
  set (P := λ a, NAtom a ∈ sup).
  assert (Hbin : expr_binders e0 = sup) by (by apply (freshen_binders sup (fd_body fd))).
  assert (HP : ∀ a, a ∈ ll_atoms e0 ++ pb_atoms e0 → P a).
  { intros a Ha. unfold P. rewrite <-Hbin. by apply ll_pb_binder. }
  assert (Hnd : NoDup (ll_atoms e0 ++ pb_atoms e0)) by (apply ll_pb_NoDup; rewrite Hbin; apply Hpk).
  assert (HPq : ∀ a, P a → a ∉ (sch_quant (fd_scheme fd)).*1).
  { intros a Ha Hq0. apply elem_of_list_fmap in Hq0 as (q0 & -> & Hq0).
    exact (pick_fresh_fd _ _ _ _ _ _ _ _ fd Hpk Ha Hfd (proj1 (quant_scheme_names _ q0 Hq0))). }
  assert (HPT : ∀ a, P a → ∀ t, t ∈ locs → loc_atom t ≠ a).
  { intros a Ha t Ht <-. apply (pick_fresh_locs _ _ _ _ _ _ _ _ _ _ t Hpk Ha Ht). by left. }
  assert (Hrb : ∀ r, r ∈ region_binders e0 → r ∉ (sch_quant (fd_scheme fd)).*2 ∧ ∀ t, t ∈ locs → pos_region (loc_pos t) ≠ r).
  { intros r Hr. assert (Hs : NRegion r ∈ sup) by (rewrite <-Hbin; by apply (proj1 region_binders_names)). split.
    - intros Hq0. apply elem_of_list_fmap in Hq0 as (q0 & -> & Hq0).
      exact (pick_fresh_fd _ _ _ _ _ _ _ _ fd Hpk Hs Hfd (proj2 (quant_scheme_names _ q0 Hq0))).
    - intros t Ht <-. apply (pick_fresh_locs _ _ _ _ _ _ _ _ _ _ t Hpk Hs Ht). right. by left. }
  destruct (sigma_par_carry DD FD Θ (fd_scheme fd) locs lout fd e0 A0 N0 Ω' D2 P HSF HR'q HL'q Hlout
    (call_root_agree DD Θ (fd_scheme fd) locs HSF Hty Hag) HP Hnd HPq HPT Hrb eq_refl HA0 HN0 Hv Hcc Hc)
    as (Hv' & Hcc' & Hc').
  split_and!; [done|done|].
  etrans; [exact Hc'|]. f_equal. unfold rl_tyctx, sl_tyctx. cbn [tc_G tc_S tc_C].
  rewrite sigma_par_result by done.
  f_equal; [f_equal|].
  - apply (comp_tenv _ _ _ _ _ _ HtpR HaR HL'nr). intros x t Hx. apply Hargq.
    apply elem_of_list_to_map_2, elem_of_zip_r in Hx. done.
  - apply (comp_locset _ _ _ _ _ _ HtpR HaR HL'nr). intros l (a & -> & Ha)%elem_of_list_to_set%elem_of_list_fmap.
    by apply Hargq.
  - apply (comp_expr _ _ _ _ _ _ HtpR HaR HL'nr). intros l Hl. destruct (Hcen l (or_introl Hl)) as [_ [Hr|Hr]] .
    + intros He. apply HR'q. by rewrite <-He.
    + intros He. apply HR's. by rewrite <-He.
Qed.

Theorem sigma_par_carry_call DD FD Θ Θc S M E f locs vs ts xs e Lb Rb sup e0 lout (Σ N : LocSet) fd A0 N0 Ω' D2 :
  WfDecl DD →
  SinglyBoundAgainst (fill E (EApp f locs vs)) FD Lb Rb →
  FunctionLookup FD f ts xs e →
  (∀ fd', fd' ∈ FD → fd_name fd' = f → ∃ Nb ks,
     TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd'))) ks) ∧
     ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd'))) ks)) →
  FreshPicks Θc S M E (EApp f locs vs) FD sup → freshen sup e = Some e0 →
  length (sch_quant ts) = length locs →
  (∀ i k qi qk li lk, sch_quant ts !! i = Some qi → sch_quant ts !! k = Some qk →
     locs !! i = Some li → locs !! k = Some lk → qi.2 = qk.2 → loc_pos li = loc_pos lk) →
  locs !! length (sch_args ts) = Some lout →
  lout ∈ N → (∀ l, l ∈ firstn (length (sch_args ts)) locs → l ∈ Σ) → Σ ∩ N = ∅ →
  (∀ i a l, sch_args ts !! i = Some a → locs !! i = Some l → TyAt DD Θ (loc_pos l) (lty_ty a)) →
  (∀ a, a ∈ sch_args ts → Θ !! pos_region (loc_pos (lty_loc a)) = Some (lty_ty a)) →
  fd ∈ FD → fd_name fd = f →
  StartedOnly DD Θ (res_region ts) (res_atom ts) A0 → SeedSet DD Θ (res_region ts) (res_atom ts) N0 →
  let σ := dapp_sigma ts locs in
  let L' := loc_atom lout in let R' := pos_region (loc_pos lout) in let π := pos_path (loc_pos lout) in
  let par := par_loc σ (res_region ts) R' in
  TValid DD FD D2 → ClauseComplete D2 →
  tconcl D2 = JExp (sl_ej (res_atom ts) (res_region ts) L' R' π
    (MkEJ Θ (fun_ctx fd) (MkAlCtx A0 N0 ∅) e0 (sch_res ts) Ω')) →
  TValid DD FD (rl_tree par D2) ∧ ClauseComplete (rl_tree par D2) ∧
  tconcl (rl_tree par D2) =
    JExp (MkEJ Θ (MkTyCtx (ls_lty σ <$> tc_G (fun_ctx fd)) (set_map (ls_loc σ) (tc_S (fun_ctx fd)))
                   (sl_cenv (res_atom ts) (res_region ts) L' R' π ∅))
      (sl_alctx (res_atom ts) (res_region ts) L' R' π (MkAlCtx A0 N0 ∅))
      (ls_expr σ e0) (MkLTy (lty_ty (sch_res ts)) lout) (sl_alctx (res_atom ts) (res_region ts) L' R' π Ω')).
Proof.
  intros Hwd Hsb Hfun Hok Hpk Hfr Hlen Hcons Hlo HlN HΣ HΣN.
  exact (sigma_par_carry_call_core DD FD Θ Θc S M E f locs vs ts xs e Lb Rb sup e0 lout fd A0 N0 Ω' D2
    Hsb Hfun Hok Hpk Hfr Hlen Hcons Hlo).
Qed.
