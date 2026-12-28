(** * lem:name-census: where a clause's names come from

    Lean: [Results/NameCensus.lean], [Results/CaseGround.lean].

    At a valid, clause-complete derivation of [case v of pats], with the
    store invariant at the judgment's own components, [A] of its sort and
    every located type of [Γ] located in [Σ]: an atom of the six components
    occurring in a clause is [M]'s, and a region of the six components
    occurring in a clause is [M]'s, or occurs in every clause with the
    shared output starting it and [A] not ([lem_name_census]).

    One induction each over expression and clause judgments, all constructive
    (an allocation environment's atoms are not decidable, so the output
    censuses are stated positively, where Lean argues by contradiction):
    - [nc_fresh]: binders are fresh for the judgment's [C], and a region
      binder is outside its [A] (fact (c));
    - [nc_frame]: a region the subject does not name is started in the output
      only if it is started in the input (fact (d));
    - [nc_atom_out], [nc_reg_out]: an atom or region of the outputs or the
      result comes from the binders or the inputs, or, for a region, is
      started in the output (Lean [freshOut_rec], [regionOut_rec]);
    - [nc_atoms], [nc_regions]: where the subject's atoms and regions come
      from (facts (a), (b)). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Results.Envs Resolve Traversal Deriv Results.Deriv Chains Typing Results.Typing
  Admission Coherent Results.Coherent Alloc StoreWF Results.AllocDomain Results.OutputAtoms Results.Inversion
  Results.Nursery Results.BinderScope Results.RegionSupport Results.MapFresh.

(** ** Small readings *)

(** [r] is started. *)
Definition nc_st (A : AEnv) (r : Region) : Prop := ∃ f, A !! r = Some (Started f).

(** Location atoms and regions, not term variables. *)
Definition nc_ob (n : Name) : Prop := match n with NVar _ => False | _ => True end.

Lemma nc_st_eq A A' r : AEnvEq A A' → nc_st A r → nc_st A' r.
Proof. intros H [f Hf]. destruct (AEnvEq_started _ _ _ _ H Hf) as (g & Hg & _). by exists g. Qed.

Lemma nc_none_eq A A' r : AEnvEq A A' → A' !! r = None → A !! r = None.
Proof. intros H Hr. apply not_elem_of_dom. rewrite (AEnvEq_dom_eq _ _ H). by apply not_elem_of_dom. Qed.

Lemma nc_names_mono (X Y : LocSet) n : (∀ x, x ∈ X → x ∈ Y) → n ∈ locset_names X → n ∈ locset_names Y.
Proof.
  intros H (x & Hx & Hn)%elem_of_locset_names. apply elem_of_locset_names. exists x. split; [by apply H|done].
Qed.

Lemma nc_loc_in n l (X : LocSet) : l ∈ X → n ∈ loc_names l → n ∈ locset_names X.
Proof. intros Hl Hn. apply elem_of_locset_names. by exists l. Qed.

(** What the three allocation updates do at the updated region. *)
Definition NcUp (A A1 : AEnv) (R : Region) : Prop :=
  nc_st A1 R ∧ (∀ r, nc_st A1 r → nc_st A r ∨ r = R) ∧ (∀ r, A1 !! r = None → A !! r = None).

Lemma nc_up_ins A A1 R f : AEnvEq (<[R := Started f]> A) A1 → NcUp A A1 R.
Proof.
  intros H. split_and!.
  - eapply nc_st_eq; [exact H|]. exists f. by rewrite lookup_insert.
  - intros r Hr. eapply nc_st_eq in Hr; [|symmetry; exact H]. destruct (decide (r = R)) as [->|Hne]; [by right|left].
    destruct Hr as [g Hg]. rewrite lookup_insert_ne in Hg by done. by exists g.
  - intros r Hr. eapply nc_none_eq in Hr; [|exact H]. apply lookup_insert_None in Hr. tauto.
Qed.

Section ops.
  Context {DD : Decls} {Θ : Theta}.

  Lemma nc_up_start A R L A1 : opt_rel AEnvEq (a_start DD Θ A R L) (Some A1) → NcUp A A1 R.
  Proof.
    destruct (a_start DD Θ A R L) eqn:E; [|done]. simpl. intros H.
    apply a_start_Some in E as (τR & _ & ->). by eapply nc_up_ins.
  Qed.

  Lemma nc_up_desc A R π L A1 : opt_rel AEnvEq (a_desc DD Θ A R π L) (Some A1) → NcUp A A1 R.
  Proof.
    destruct (a_desc DD Θ A R π L) eqn:E; [|done]. simpl. intros H.
    apply a_desc_Some in E as (τR & f & _ & _ & _ & ->). by eapply nc_up_ins.
  Qed.

  Lemma nc_up_point A R π L A1 : opt_rel AEnvEq (a_point DD Θ A R π L) (Some A1) → NcUp A A1 R.
  Proof.
    destruct (a_point DD Θ A R π L) eqn:E; [|done]. simpl. intros H.
    apply a_point_Some in E as (τR & f & _ & _ & _ & ->). by eapply nc_up_ins.
  Qed.

  (** A descendant update leaves startedness alone: its region was started. *)
  Lemma nc_desc_st A R π L A1 r : opt_rel AEnvEq (a_desc DD Θ A R π L) (Some A1) → nc_st A1 r → nc_st A r.
  Proof.
    destruct (a_desc DD Θ A R π L) eqn:E; [|done]. simpl. intros H Hr.
    apply a_desc_Some in E as (τR & f & _ & _ & Hf & ->).
    eapply nc_st_eq in Hr; [|symmetry; exact H]. destruct (decide (r = R)) as [->|Hne]; [by exists f|].
    destruct Hr as [g Hg]. rewrite lookup_insert_ne in Hg by done. by exists g.
  Qed.
End ops.

(** ** A view of every node, with its subject's syntax *)

Section view.
  Context {DD : Decls} {FD : list FunDecl}.

  Lemma nc_val t Θ G Ω v τ Ω' : TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω (EVal v) τ Ω') →
    lty_loc τ ∈ tc_S G ∧ AlCtxEq Ω' Ω ∧ ∀ n, nc_ob n → n ∈ val_names v → n ∈ locset_names (tc_S G).
  Proof.
    intros Hv Hc. destruct G as [Γ Σ C]. destruct v as [x|l].
    - destruct (tinv_var _ _ _ _ _ _ _ Hv Hc) as (_ & _ & HS & _ & HΩ). split_and!; [done|done|].
      intros n Hn Hin. simpl in Hin. apply elem_of_list_singleton in Hin as ->. done.
    - destruct (tinv_concloc _ _ _ _ _ _ _ Hv Hc) as (_ & Hl & HS & _ & HΩ). split_and!; [by rewrite Hl|done|].
      intros n Hn Hin. by eapply nc_loc_in.
  Qed.

  Inductive NcView (t : rtree TLabel) : Prop :=
    | NV_leaf lab ks Θ Γ Σ C A N U e τ A' N' U' :
        t = RNode lab ks → lconcl lab = JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e τ (MkAlCtx A' N' U')) →
        (∀ n, nc_ob n → n ∈ expr_names e → n ∈ locset_names Σ ∨ n ∈ locset_names N) →
        expr_binders e = [] → (lty_loc τ ∈ Σ ∨ lty_loc τ ∈ N) →
        (∀ x, x ∈ N' → x ∈ N) → (∀ x, x ∈ U' → x ∈ U ∨ x = lty_loc τ) →
        (∀ r, nc_st A' r → nc_st A r) →
        (∀ La, AEnvOcc A' (NAtom La) → AEnvOcc A (NAtom La) ∨ La = loc_atom (lty_loc τ)) → NcView t
    | NV_let lab mid k0 k1 Θ Γ Σ C A N U x t1 e1 e2 τ A' N' U' Ω0 O0 Ω1 O1 :
        t = RNode lab [k0; k1] →
        lconcl lab = JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELet x t1 e1 e2) τ (MkAlCtx A' N' U')) →
        tconcl k0 = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω0 e1 t1 O0) → AlCtxEq Ω0 (MkAlCtx A N U) → AlCtxEq O0 mid →
        tconcl k1 = JExp (MkEJ Θ (MkTyCtx (<[x := t1]> Γ) (Σ ∪ {[lty_loc t1]}) C) Ω1 e2 τ O1) →
        AlCtxEq Ω1 mid → AlCtxEq O1 (MkAlCtx A' N' U') → NcView t
    | NV_letloc lab k Θ Γ Σ C A N U l le e τ A' N' U' A1 N1 Ok :
        t = RNode lab [k] →
        lconcl lab = JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc l le e) τ (MkAlCtx A' N' U')) →
        tconcl k = JExp (MkEJ Θ (MkTyCtx Γ Σ (<[l := le]> C)) (MkAlCtx A1 N1 U) e τ Ok) →
        AlCtxEq Ok (MkAlCtx A' N' U') →
        FreshCtx (NAtom (loc_atom l)) (MkTyCtx Γ Σ C) (MkAlCtx A N U) →
        (∀ x, x ∈ N1 → x ∈ N ∨ (loc_atom x = loc_atom l ∧ pos_region (loc_pos x) = pos_region (loc_pos l))) →
        (∀ La, AEnvOcc A1 (NAtom La) → AEnvOcc A (NAtom La) ∨ La = loc_atom l) →
        NcUp A A1 (pos_region (loc_pos l)) →
        (∀ n, nc_ob n → n ∈ locexpr_names le →
           n = NRegion (pos_region (loc_pos l)) ∨ n ∈ locset_names Σ ∨ n ∈ locset_names N) →
        NcView t
    | NV_letregion lab k Θ G A N U R τa e τ A' N' U' A1 A2 U2 Ok :
        t = RNode lab [k] →
        lconcl lab = JExp (MkEJ Θ G (MkAlCtx A N U) (ELetRegion R τa e) τ (MkAlCtx A' N' U')) →
        tconcl k = JExp (MkEJ (<[R := τa]> Θ) G (MkAlCtx A1 N U) e τ Ok) →
        A !! R = None → AEnvEq A1 (<[R := Unstarted]> A) → FreshCtx (NRegion R) G (MkAlCtx A N U) →
        AEnvEq (ac_A Ok) A2 → ac_N Ok = N' → ac_U Ok = U2 → AEnvEq A' (a_remove A2 R) →
        U' = filter (λ x, pos_region (loc_pos x) ≠ R) U2 → NcView t
    | NV_case lab ks s Θ G Ω v pats τ Ω' k0 Ω0 O0 :
        t = RNode lab ks → lconcl lab = JExp (MkEJ Θ G Ω (ECase v pats) τ Ω') → lrule lab = RCase s →
        length ks = S (length pats) → ks !! 0 = Some k0 →
        tconcl k0 = JExp (MkEJ Θ G Ω0 (EVal v) s O0) → AlCtxEq Ω0 Ω →
        (∀ i p k, pats !! i = Some p → ks !! S i = Some k →
           ∃ Ωc Oc, tconcl k = JPat (MkPJ Θ s G Ωc p τ Oc) ∧ AlCtxEq Ωc Ω ∧ AlCtxEq Oc Ω') →
        NcView t
    | NV_pat lab k Θ s Γ Σ C Ω K bs e τ Ω' Ωb Ob :
        t = RNode lab [k] → lconcl lab = JPat (MkPJ Θ s (MkTyCtx Γ Σ C) Ω (PClause K bs e) τ Ω') →
        (∀ b, b ∈ bs → FreshCtx (NAtom (loc_atom (lty_loc b.2))) (MkTyCtx Γ Σ C) Ω) →
        (∀ b, b ∈ bs → pos_region (loc_pos (lty_loc b.2)) = pos_region (loc_pos (lty_loc s))) →
        tconcl k = JExp (MkEJ Θ (MkTyCtx (bind_vars Γ bs) (bind_locs Σ bs) C) Ωb e τ Ob) →
        AlCtxEq Ωb Ω → AlCtxEq Ob Ω' → NcView t.

  Lemma nc_arg_names (args : list Val) (P : Name → Prop) n :
    (∀ i v, args !! i = Some v → n ∈ val_names v → P n) → n ∈ mjoin (val_names <$> args) → P n.
  Proof.
    intros H (ns & Hn & (v & -> & Hv)%elem_of_list_fmap)%elem_of_list_join.
    apply elem_of_list_lookup in Hv as [i Hi]. by apply (H i v).
  Qed.

  Lemma nc_loc_names (locs : list Loc) (P : Name → Prop) n :
    (∀ i l, locs !! i = Some l → n ∈ loc_names l → P n) → n ∈ mjoin (loc_names <$> locs) → P n.
  Proof.
    intros H (ns & Hn & (v & -> & Hv)%elem_of_list_fmap)%elem_of_list_join.
    apply elem_of_list_lookup in Hv as [i Hi]. by apply (H i v).
  Qed.

  Theorem nc_view t : TValid DD FD t → IsExpOrPat (tconcl t) → NcView t.
  Proof.
    intros Hv Hep. destruct t as [[r J] ks]. unfold tconcl in Hep. simpl in Hep.
    destruct J as [j|j| |]; try contradiction.
    - destruct j as [Θ [Γ Σ C] [A N U] e τ [A' N' U']].
      assert (Hc : tconcl (RNode (MkTLabel r (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e τ (MkAlCtx A' N' U')))) ks) =
                   JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e τ (MkAlCtx A' N' U'))) by reflexivity.
      destruct e as [v|f locs args|K l args|x t1 e1 e2|l le e0|R τa e0|v pats].
      + destruct (nc_val _ _ _ _ _ _ _ Hv Hc) as (HS & (HA & HN & HU) & Hn). simpl in *.
        eapply NV_leaf; [done|done| |done|by left| | | |].
        * intros n Ho Hin. left. by apply Hn.
        * intros y Hy. by rewrite <-HN.
        * intros y Hy. left. by rewrite <-HU.
        * intros r' Hr'. by eapply nc_st_eq.
        * intros La Ho. left. by apply (AEnvOcc_proper _ _ _ HA).
      + destruct (tinv_app _ _ _ _ _ _ _ _ _ Hv Hc) as (ts & xs & ef & ks' & Ht & Hr & Hlen & Hk). injection Ht as -> ->.
        simpl in Hr. destruct Hr as (_ & _ & Hla & Hll & _ & _ & Hout & _ & HN0 & _ & _ & _ & HA & HN' & HU).
        (* each argument's value premise *)
        assert (Hargs : ∀ i v, args !! i = Some v → ∃ k l' τk Ωk Ok, ks' !! i = Some k ∧ locs !! i = Some l' ∧ lty_loc τk = l' ∧
                  tconcl k = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ωk (EVal v) τk Ok) ∧ TValid DD FD k).
        { intros i v Hi. destruct (lookup_lt_is_Some_2 ks' i) as [k Hki]; [rewrite Hlen; by eapply lookup_lt_Some|].
          destruct (Hk i v k Hi Hki) as (Hvk & a & l' & _ & Hl' & Hp).
          apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & _ & _ & _ & _).
          exists k, l', (MkLTy (lty_ty a) l'), (MkAlCtx A0 N0 U0), O0. split_and!; [done|done|reflexivity|exact Hc0|done]. }
        eapply NV_leaf; [done|done| |done|by right| | | |].
        * intros n Ho Hin. cbn [expr_names] in Hin. apply elem_of_cons in Hin as [->|Hin]; [done|].
          apply elem_of_app in Hin as [Hin|Hin].
          -- revert Hin. apply (nc_loc_names locs (λ n, n ∈ locset_names Σ ∨ n ∈ locset_names N)). intros i l Hl Hn.
             destruct (decide (i < length args)) as [Hlt|Hge].
             ++ destruct (lookup_lt_is_Some_2 args i) as [v Hvi]; [done|].
                destruct (Hargs i v Hvi) as (k & l' & τk & Ωk & Ok & _ & Hl' & Hτ & Hck & Hvk).
                destruct (nc_val _ _ _ _ _ _ _ Hvk Hck) as (HS & _ & _). simpl in HS. rewrite Hl in Hl'.
                injection Hl' as <-. rewrite <-Hτ in Hn. left. by eapply nc_loc_in.
             ++ assert (i = length args) as ->. { apply lookup_lt_Some in Hl. lia. }
                rewrite Hout in Hl. injection Hl as <-. right. by eapply nc_loc_in.
          -- revert Hin. apply (nc_arg_names args (λ n, n ∈ locset_names Σ ∨ n ∈ locset_names N)). intros i v Hvi Hn.
             destruct (Hargs i v Hvi) as (k & l' & τk & Ωk & Ok & _ & _ & _ & Hck & Hvk).
             destruct (nc_val _ _ _ _ _ _ _ Hvk Hck) as (_ & _ & Hnn). left. by apply Hnn.
        * intros y Hy. by apply HN' in Hy as [? _].
        * intros y Hy. rewrite HU in Hy. set_solver.
        * intros r' Hr'. eapply nc_st_eq; [exact HA|done].
        * intros La Ho. left. by apply (AEnvOcc_proper _ _ _ HA).
      + destruct (tinv_data _ _ _ _ _ _ _ _ _ Hv Hc) as (τs & Ls & Ls' & ks' & Ht & Hr & Hlen & Hk). injection Ht as -> ->.
        simpl in Hr.
        destruct Hr as (Hl & _ & _ & _ & _ & _ & _ & _ & _ & HlN & _ & _ & _ & _ & _ & _ & _ & HA & HN' & HU').
        eapply NV_leaf; [done|done| |done| | | | |].
        * intros n Ho Hin. cbn [expr_names] in Hin. apply elem_of_app in Hin as [Hin|Hin].
          -- right. by eapply nc_loc_in.
          -- revert Hin. apply (nc_arg_names args (λ n, n ∈ locset_names Σ ∨ n ∈ locset_names N)). intros i v Hvi Hn.
             destruct (lookup_lt_is_Some_2 ks' i) as [k Hki]; [rewrite Hlen; by eapply lookup_lt_Some|].
             destruct (Hk i v k Hvi Hki) as (Hvk & H1 & H2).
             destruct (decide (i < num_factored τs (lty_ty τ))) as [Hm|Hm].
             ++ destruct (H1 Hm) as (τj & _ & Hp). apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & _).
                destruct (nc_val _ _ _ _ _ _ _ Hvk Hc0) as (_ & _ & Hnn). left. by apply Hnn.
             ++ destruct (H2 ltac:(lia)) as (a & _ & Hp). apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & _).
                destruct (nc_val _ _ _ _ _ _ _ Hvk Hc0) as (_ & _ & Hnn). left. by apply Hnn.
        * right. by rewrite Hl.
        * intros y Hy. by apply HN' in Hy as [? _].
        * intros y Hy. rewrite Hl. apply HU' in Hy as [(? & _)|?]; [by left|by right].
        * intros r' Hr'. by eapply nc_desc_st.
        * intros La Ho. rewrite Hl. destruct (optrel_desc_occ (DD := DD) (Θ := Θ) _ _ _ _ _ _ HA Ho) as [->|?]; [by right|by left].
      + destruct (tinv_let _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (mid & k0 & k1 & Ht & _ & _ & H0 & H1). injection Ht as -> ->.
        apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & HA0 & <- & <- & HO0).
        apply ExpPrem_inv in H1 as (G1 & A1 & N1 & U1 & O1 & Hc1 & <- & HA1 & <- & <- & HO1).
        eapply (NV_let _ _ mid k0 k1); [done|done|exact Hc0| |by symmetry|exact Hc1| |by symmetry].
        * apply AlCtxEq_mk_l. by symmetry.
        * destruct mid. apply AlCtxEq_mk_l. by symmetry.
      + destruct le as [R τ0|l' K|t'|l' K jj t0].
        * destruct (tinv_start _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (k & Ht & Hr & _ & Hp). injection Ht as -> ->.
          simpl in Hr. destruct Hr as (Hpos & _ & _ & Hfr & _ & _).
          apply ExpPrem_inv in Hp as (G1 & A1 & N1 & U1 & O1 & Hc1 & <- & HA1 & HN1 & <- & HO1).
          eapply NV_letloc; [done|done|exact Hc1|by symmetry|exact Hfr| | | |].
          -- intros y Hy. apply HN1 in Hy as [Hy|(π & Hπ & ->)]; [by left|right]. by rewrite Hpos.
          -- intros La Ho. destruct (optrel_start_occ (DD := DD) (Θ := Θ) _ _ _ _ _ HA1 Ho) as [->|?]; [by right|by left].
          -- rewrite Hpos. by eapply nc_up_start.
          -- intros n Ho Hin. simpl in Hin. apply elem_of_list_singleton in Hin as ->. left. by rewrite Hpos.
        * destruct (tinv_tags _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (τs & L0 & k & Ht & Hr & _ & Hp). injection Ht as -> ->.
          simpl in Hr. destruct Hr as (_ & _ & Hl'N & _ & _ & _ & Hfr & _ & _).
          apply ExpPrem_inv in Hp as (G1 & A1 & N1 & U1 & O1 & Hc1 & <- & HA1 & HN1 & <- & HO1).
          eapply NV_letloc; [done|done|exact Hc1|by symmetry|exact Hfr| | | |].
          -- intros y Hy. apply HN1 in Hy as [[Hy|(q & Hq & ->)] _]; [by left|by right].
          -- intros La Ho. destruct (optrel_desc_occ (DD := DD) (Θ := Θ) _ _ _ _ _ _ HA1 Ho) as [->|?]; [by right|by left].
          -- by eapply nc_up_desc.
          -- intros n Ho Hin. right; right. by eapply nc_loc_in.
        * destruct (tinv_after _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (k & Ht & Hr & _ & Hp). injection Ht as -> ->.
          simpl in Hr. destruct Hr as (_ & _ & Hl'S & _ & _ & _ & _ & _ & Hfr & _ & _).
          apply ExpPrem_inv in Hp as (G1 & A1 & N1 & U1 & O1 & Hc1 & <- & HA1 & HN1 & <- & HO1).
          eapply NV_letloc; [done|done|exact Hc1|by symmetry|exact Hfr| | | |].
          -- intros y Hy. apply HN1 in Hy as [Hy|(q & Hq & ->)]; [by left|by right].
          -- intros La Ho. destruct (optrel_desc_occ (DD := DD) (Θ := Θ) _ _ _ _ _ _ HA1 Ho) as [->|?]; [by right|by left].
          -- by eapply nc_up_desc.
          -- intros n Ho Hin. right; left. by eapply nc_loc_in.
        * destruct (tinv_field _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (k & Ht & Hr & _ & Hp). injection Ht as -> ->.
          simpl in Hr. destruct Hr as (_ & _ & _ & Hl'N & Ht0 & _ & _ & _ & Hfr & _ & _).
          apply ExpPrem_inv in Hp as (G1 & A1 & N1 & U1 & O1 & Hc1 & <- & HA1 & <- & <- & HO1).
          eapply NV_letloc; [done|done|exact Hc1|by symmetry|exact Hfr| | | |].
          -- intros y Hy. apply elem_of_union in Hy as [Hy|Hy%elem_of_singleton]; [by left|right]. by subst y.
          -- intros La Ho. destruct (optrel_point_occ (DD := DD) (Θ := Θ) _ _ _ _ _ _ HA1 Ho) as [->|?]; [by right|by left].
          -- by eapply nc_up_point.
          -- intros n Ho Hin. cbn [locexpr_names] in Hin. apply elem_of_app in Hin as [Hin|Hin].
             ++ right; right. by eapply nc_loc_in.
             ++ right; left. by eapply nc_loc_in.
      + destruct (tinv_letregion _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (A2 & U2 & k & Ht & Hr & _ & Hp). injection Ht as -> ->.
        simpl in Hr. destruct Hr as (_ & Hfr & _ & _ & _ & HA' & HU').
        apply ExpPrem_inv in Hp as (G1 & A1 & N1 & U1 & O1 & Hc1 & <- & HA1 & <- & <- & (HOA & HON & HOU)).
        apply insert_cases in HA1 as [HRn HA1].
        eapply NV_letregion; [done|done|exact Hc1|done|exact HA1|done|exact HOA|exact HON|exact HOU|exact HA'|exact HU'].
      + destruct (tinv_case _ _ _ _ _ _ _ _ Hv Hc) as (s & ks' & Ht & _ & Hlen & (k0 & Hk0 & _ & Hp0) & Hcl). injection Ht as -> ->.
        apply ExpPrem_inv in Hp0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & HA0 & <- & <- & _).
        eapply NV_case; [done|done|done|done|exact Hk0|exact Hc0| |].
        * apply AlCtxEq_mk_l. by symmetry.
        * intros i p k Hp Hk'. destruct (Hcl i p k Hp Hk') as (_ & Hpp).
          apply PatPrem_inv in Hpp as (Gc & Ac & Nc & Uc & Oc & Hcc & <- & HA2 & <- & <- & HO).
          exists (MkAlCtx Ac N U), Oc. split_and!; [exact Hcc| |by symmetry]. apply AlCtxEq_mk_l. by symmetry.
    - destruct j as [Θ s [Γ Σ C] Ω [K bs e] τ Ω'].
      assert (Hc : tconcl (RNode (MkTLabel r (JPat (MkPJ Θ s (MkTyCtx Γ Σ C) Ω (PClause K bs e) τ Ω'))) ks) =
                   JPat (MkPJ Θ s (MkTyCtx Γ Σ C) Ω (PClause K bs e) τ Ω')) by reflexivity.
      destruct (tinv_pattern _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (k & Ht & Hr & _ & Hp). injection Ht as -> ->.
      apply ExpPrem_inv in Hp as (Gb & Ab & Nb & Ub & Ob & Hcb & <- & HAb & <- & <- & HOb).
      simpl in Hr. destruct Hr as (_ & Hfr & _ & _ & _ & Hpos).
      eapply NV_pat; [done|done| | |exact Hcb| |by symmetry].
      + intros b Hb. apply elem_of_list_lookup in Hb as [i Hi]. by apply (Hfr i b).
      + intros b Hb. apply elem_of_list_lookup in Hb as [i Hi]. rewrite (Hpos i b Hi).
        destruct (decide _); simpl; [|done]. by destruct (loc_pos (lty_loc s)).
      + destruct Ω. apply AlCtxEq_mk_l. by symmetry.
  Qed.
End view.

(** ** Names of the syntax *)

Lemma nc_union_names (X : LocSet) l n : n ∈ locset_names (X ∪ {[l]}) → n ∈ locset_names X ∨ n ∈ loc_names l.
Proof.
  intros (x & Hx & Hn)%elem_of_locset_names. apply elem_of_union in Hx as [Hx|Hx%elem_of_singleton].
  - left. by eapply nc_loc_in.
  - subst x. by right.
Qed.

Lemma nc_bind_names Σ bs n : n ∈ locset_names (bind_locs Σ bs) →
  n ∈ locset_names Σ ∨ ∃ b, b ∈ bs ∧ n ∈ lty_names b.2.
Proof.
  intros (x & Hx & Hn)%elem_of_locset_names. apply bind_locs_elem in Hx as [Hx|(i & b & Hb & ->)].
  - left. by eapply nc_loc_in.
  - right. exists b. split; [by eapply elem_of_list_lookup_2|done].
Qed.

Lemma nc_case_binders v pats i p n : pats !! i = Some p → n ∈ pat_binders_names p → n ∈ expr_binders (ECase v pats).
Proof.
  intros Hi Hn. simpl. apply elem_of_list_join. exists (pat_binders_names p).
  split; [done|]. apply elem_of_list_In, in_map, elem_of_list_In. by eapply elem_of_list_lookup_2.
Qed.

Lemma nc_case_binders_inv v pats n : n ∈ expr_binders (ECase v pats) →
  ∃ i p, pats !! i = Some p ∧ n ∈ pat_binders_names p.
Proof.
  simpl. intros (ns & Hn & Hns)%elem_of_list_join. apply elem_of_list_In, in_map_iff in Hns as (p & <- & Hp).
  apply elem_of_list_In, elem_of_list_lookup in Hp as [i Hi]. by exists i, p.
Qed.

Lemma nc_case_names_inv v pats n : n ∈ expr_names (ECase v pats) →
  n ∈ val_names v ∨ ∃ i p, pats !! i = Some p ∧ n ∈ pat_names p.
Proof.
  cbn [expr_names]. intros [Hn|(ns & Hn & Hns)%elem_of_list_join]%elem_of_app; [by left|right].
  apply elem_of_list_In, in_map_iff in Hns as (p & <- & Hp).
  apply elem_of_list_In, elem_of_list_lookup in Hp as [i Hi]. by exists i, p.
Qed.

Lemma nc_pat_binders K bs e n : n ∈ pat_binders_names (PClause K bs e) →
  n ∈ expr_binders e ∨ ∃ b, b ∈ bs ∧ (n = NVar b.1 ∨ n = NAtom (loc_atom (lty_loc b.2))).
Proof.
  cbn [pat_binders_names]. intros [(ns & Hn & (b & -> & Hb)%elem_of_list_fmap)%elem_of_list_join|Hn]%elem_of_app; [right|by left].
  exists b. split; [done|]. set_solver.
Qed.

Lemma nc_pat_binder K bs e b : b ∈ bs → NAtom (loc_atom (lty_loc b.2)) ∈ pat_binders_names (PClause K bs e).
Proof.
  intros Hb. cbn [pat_binders_names]. apply elem_of_app. left. apply elem_of_list_join.
  exists [NVar b.1; NAtom (loc_atom (lty_loc b.2))]. split; [set_solver|]. apply elem_of_list_fmap. by exists b.
Qed.

Lemma nc_pat_body K bs e n : n ∈ expr_binders e → n ∈ pat_binders_names (PClause K bs e).
Proof. intros Hn. cbn [pat_binders_names]. apply elem_of_app. by right. Qed.

Lemma nc_pat_names K bs e n : n ∈ pat_names (PClause K bs e) →
  n ∈ expr_names e ∨ ∃ b, b ∈ bs ∧ (n = NVar b.1 ∨ n ∈ lty_names b.2).
Proof.
  cbn [pat_names]. intros [(ns & Hn & (b & -> & Hb)%elem_of_list_fmap)%elem_of_list_join|Hn]%elem_of_app; [right|by left].
  exists b. split; [done|]. set_solver.
Qed.

Lemma nc_cenv_ins (C : CEnv) l le n : C !! l = None → n ∈ cenv_names C → n ∈ cenv_names (<[l := le]> C).
Proof.
  intros Hl (k & e & Hk & Hn)%elem_of_cenv_names. apply elem_of_cenv_names. exists k, e. split; [|done].
  rewrite lookup_insert_ne; [done|]. intros <-. congruence.
Qed.

Lemma nc_fresh_key (C : CEnv) l : Fresh (NAtom (loc_atom l)) (cenv_names C) → C !! l = None.
Proof.
  intros Hf. destruct (C !! l) as [e|] eqn:Hl; [|done]. exfalso. apply Hf. by eapply cenv_key_atom.
Qed.

Lemma nc_st_ins A R r : nc_st (<[R := Unstarted]> A) r → nc_st A r ∧ r ≠ R.
Proof.
  intros [f Hf]. destruct (decide (r = R)) as [->|Hne]; [by rewrite lookup_insert in Hf|].
  rewrite lookup_insert_ne in Hf by done. split; [by exists f|done].
Qed.

Lemma nc_none_ins A A1 R r : AEnvEq A1 (<[R := Unstarted]> A) → A1 !! r = None → A !! r = None.
Proof.
  intros H Hr. symmetry in H. eapply nc_none_eq in Hr; [|exact H]. apply lookup_insert_None in Hr. tauto.
Qed.

Lemma nc_occ_ins A R L : AEnvOcc (<[R := Unstarted]> A) (NAtom L) → AEnvOcc A (NAtom L).
Proof.
  intros (R' & s & Hs & Ho). apply lookup_insert_Some in Hs as [[_ <-]|[_ Hs]].
  - destruct Ho as [Ho|Ho]; [discriminate|done].
  - by exists R', s.
Qed.

Lemma nc_st_remove A R r : nc_st A r → r ≠ R → nc_st (a_remove A R) r.
Proof. intros [f Hf] Hne. exists f. unfold a_remove. by rewrite lookup_delete_ne. Qed.

Lemma nc_remove_st A R r : nc_st (a_remove A R) r → nc_st A r.
Proof.
  intros [f Hf]. unfold a_remove in Hf. apply lookup_delete_Some in Hf as [_ Hf]. by exists f.
Qed.

(** ** Started and defined along a derivation *)

Section along.
  Context {DD : Decls} {FD : list FunDecl}.

  Lemma nc_st_out k Θ G Ω e τ O r : TValid DD FD k → ClauseComplete k → tconcl k = JExp (MkEJ Θ G Ω e τ O) →
    nc_st (ac_A Ω) r → nc_st (ac_A O) r.
  Proof.
    intros Hv Hcc Hc [f Hf]. destruct (alloc_io k Hv Hcc (ac_A Ω) (ac_A O)) as [_ HS]; [by rewrite Hc|by rewrite Hc|].
    exact (HS r f Hf).
  Qed.

  Lemma nc_none_out k Θ G Ω e τ O r : TValid DD FD k → ClauseComplete k → tconcl k = JExp (MkEJ Θ G Ω e τ O) →
    ac_A O !! r = None → ac_A Ω !! r = None.
  Proof.
    intros Hv Hcc Hc Hr. destruct (alloc_io k Hv Hcc (ac_A Ω) (ac_A O)) as [Hd _]; [by rewrite Hc|by rewrite Hc|].
    apply not_elem_of_dom. rewrite <-Hd. by apply not_elem_of_dom.
  Qed.

  (** Children of a valid, clause-complete node. *)
  Local Ltac mk_IHk IH Hv Hcc :=
    let i := fresh "i" in let k := fresh "k" in let Hk := fresh "Hk" in let He := fresh "He" in
    intros i k Hk He; destruct (child_ok _ _ _ _ Hv Hcc Hk) as [? ?]; rewrite Forall_forall in IH;
    apply IH; [by eapply elem_of_list_lookup_2|done|done|done].

  (** A T-Case node of a clause-complete tree: its first clause's child. *)
  Lemma nc_clause0 lab ks s Θ G Ω v pats τ Ω' :
    ClauseComplete (RNode lab ks) → lconcl lab = JExp (MkEJ Θ G Ω (ECase v pats) τ Ω') → lrule lab = RCase s →
    length ks = S (length pats) → ∃ p k, pats !! 0 = Some p ∧ ks !! 1 = Some k.
  Proof.
    intros Hcc Hl Hr Hlen. destruct (cc_clause _ _ _ _ _ _ _ _ _ _ Hcc Hl Hr) as [p Hp].
    destruct (lookup_lt_is_Some_2 ks 1) as [k Hk]; [rewrite Hlen; apply lookup_lt_Some in Hp; lia|]. by exists p, k.
  Qed.

  Lemma nc_clause_at (ks : list (rtree TLabel)) (pats : list Pat) i p : length ks = S (length pats) → pats !! i = Some p → ∃ k, ks !! S i = Some k.
  Proof.
    intros Hlen Hp. apply lookup_lt_is_Some_2. rewrite Hlen. apply lookup_lt_Some in Hp. lia.
  Qed.

  (** *** Fact (c): binders are fresh *)

  Definition NcF (bn : list Name) (C : CEnv) (A : AEnv) : Prop :=
    (∀ L, NAtom L ∈ bn → NAtom L ∉ cenv_names C) ∧
    (∀ R, NRegion R ∈ bn → NRegion R ∉ cenv_names C ∧ A !! R = None).

  Definition NcFJ (J : Judg) : Prop :=
    match J with
    | JExp j => NcF (expr_binders (ej_e j)) (tc_C (ej_ty j)) (ac_A (ej_in j))
    | JPat j => NcF (pat_binders_names (pj_pat j)) (tc_C (pj_ty j)) (ac_A (pj_in j))
    | _ => True
    end.

  Theorem nc_fresh t : TValid DD FD t → ClauseComplete t → IsExpOrPat (tconcl t) → NcFJ (tconcl t).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc Hep.
    assert (IHk : ∀ i k, ks !! i = Some k → IsExpOrPat (tconcl k) → NcFJ (tconcl k)) by mk_IHk IH Hv Hcc.
    assert (Hok : ∀ i k, ks !! i = Some k → TValid DD FD k ∧ ClauseComplete k).
    { intros i k Hk. by eapply child_ok. }
    destruct (nc_view _ Hv Hep) as
      [lab0 ks0 Θ Γ Σ C A N U e τ A' N' U' Ht Hl Hn Hb HτN HN' HU' Hst Hocc
      |lab0 mid k0 k1 Θ Γ Σ C A N U x t1 e1 e2 τ A' N' U' Ω0 O0 Ω1 O1 Ht Hl Hc0 HΩ0 HO0 Hc1 HΩ1 HO1
      |lab0 k Θ Γ Σ C A N U l le e τ A' N' U' A1 N1 Ok Ht Hl Hck HOk Hfr HN1 HA1 Hup Hle
      |lab0 k Θ G A N U R τa e τ A' N' U' A1 A2 U2 Ok Ht Hl Hck HRn HA1 Hfr HOA HON HOU HA' HU'
      |lab0 ks0 s Θ G Ω v pats τ Ω' k0 Ω0 O0 Ht Hl Hr Hlen Hk0 Hc0 HΩ0 Hcl
      |lab0 k Θ s Γ Σ C Ω K bs e τ Ω' Ωb Ob Ht Hl Hfr Hbp Hck HΩb HOb];
      injection Ht as <- ->; unfold tconcl; simpl; rewrite Hl; simpl.
    - rewrite Hb. split; intros ? Hin; by apply not_elem_of_nil in Hin.
    - pose proof (IHk 0 k0 eq_refl ltac:(by rewrite Hc0)) as H0. rewrite Hc0 in H0.
      pose proof (IHk 1 k1 eq_refl ltac:(by rewrite Hc1)) as H1. rewrite Hc1 in H1. simpl in H0, H1.
      destruct H0 as [Ha0 Hr0], H1 as [Ha1 Hr1]. destruct (Hok 0 k0 eq_refl) as [Hv0 Hcc0].
      destruct HΩ0 as (HA0 & _ & _), HO0 as (HM0 & _ & _), HΩ1 as (HM1 & _ & _). simpl in HA0.
      split.
      + intros L Hin. apply elem_of_cons in Hin as [Hin|Hin]; [discriminate|].
        apply elem_of_app in Hin as [Hin|Hin]; [by apply Ha0|by apply Ha1].
      + intros R Hin. apply elem_of_cons in Hin as [Hin|Hin]; [discriminate|].
        apply elem_of_app in Hin as [Hin|Hin].
        * destruct (Hr0 R Hin) as [HC HN]. split; [done|]. eapply nc_none_eq; [symmetry; exact HA0|exact HN].
        * destruct (Hr1 R Hin) as [HC HN]. split; [done|].
          eapply nc_none_eq; [symmetry; exact HA0|].
          eapply nc_none_out; [exact Hv0|exact Hcc0|exact Hc0|].
          eapply nc_none_eq; [exact HM0|]. eapply nc_none_eq; [symmetry; exact HM1|exact HN].
    - pose proof (IHk 0 k eq_refl ltac:(by rewrite Hck)) as H. rewrite Hck in H. simpl in H. destruct H as [Ha Hr].
      destruct Hfr as (_ & _ & HfC & _). simpl in HfC. pose proof (nc_fresh_key _ _ HfC) as Hkey.
      split.
      + intros L Hin. apply elem_of_cons in Hin as [Hin|Hin].
        * injection Hin as ->. exact HfC.
        * intros HC. exact (Ha L Hin (nc_cenv_ins _ _ le _ Hkey HC)).
      + intros R Hin. apply elem_of_cons in Hin as [Hin|Hin]; [discriminate|].
        destruct (Hr R Hin) as [HC HN]. split; [intros HC'; exact (HC (nc_cenv_ins _ _ le _ Hkey HC'))|].
        destruct Hup as (_ & _ & Hup). by apply Hup.
    - pose proof (IHk 0 k eq_refl ltac:(by rewrite Hck)) as H. rewrite Hck in H. simpl in H. destruct H as [Ha Hr].
      destruct Hfr as (_ & _ & HfC & _).
      split.
      + intros L Hin. apply elem_of_cons in Hin as [Hin|Hin]; [discriminate|by apply Ha].
      + intros R0 Hin. apply elem_of_cons in Hin as [Hin|Hin].
        * injection Hin as ->. by split.
        * destruct (Hr R0 Hin) as [HC HN]. split; [done|]. by eapply nc_none_ins.
    - assert (Hc' : ∀ n, n ∈ expr_binders (ECase v pats) → ∃ i p Ωc k Oc, pats !! i = Some p ∧ n ∈ pat_binders_names p ∧
                ks0 !! S i = Some k ∧ tconcl k = JPat (MkPJ Θ s G Ωc p τ Oc) ∧ AlCtxEq Ωc Ω).
      { intros n Hin. apply nc_case_binders_inv in Hin as (i & p & Hp & Hin).
        destruct (nc_clause_at _ _ _ _ Hlen Hp) as [k Hk].
        destruct (Hcl i p k Hp Hk) as (Ωc & Oc & Hc & HΩc & _). by exists i, p, Ωc, k, Oc. }
      split.
      + intros L Hin. destruct (Hc' _ Hin) as (i & p & Ωc & k & Oc & _ & Hin' & Hk & Hc & _).
        pose proof (IHk (S i) k Hk ltac:(by rewrite Hc)) as H. rewrite Hc in H. by apply H.
      + intros R Hin. destruct (Hc' _ Hin) as (i & p & Ωc & k & Oc & _ & Hin' & Hk & Hc & (HAc & _)).
        pose proof (IHk (S i) k Hk ltac:(by rewrite Hc)) as H. rewrite Hc in H.
        destruct (proj2 H R Hin') as [HC HN]. split; [done|]. eapply nc_none_eq; [symmetry; exact HAc|exact HN].
    - pose proof (IHk 0 k eq_refl ltac:(by rewrite Hck)) as H. rewrite Hck in H. simpl in H. destruct H as [Ha Hr].
      destruct HΩb as (HAb & _ & _).
      split.
      + intros L Hin. apply (nc_pat_binders K bs e) in Hin as [Hin|(b & Hb & [Heq|Heq])]; [by apply Ha|discriminate|].
        injection Heq as ->. by destruct (Hfr b Hb) as (_ & _ & ? & _).
      + intros R Hin. apply (nc_pat_binders K bs e) in Hin as [Hin|(b & Hb & [Heq|Heq])]; [|discriminate|discriminate].
        destruct (Hr R Hin) as [HC HN]. split; [done|]. eapply nc_none_eq; [symmetry; exact HAb|exact HN].
  Qed.

  (** *** Fact (d): the frame *)

  Definition NcFrJ (J : Judg) : Prop :=
    match J with
    | JExp j => ∀ r, NRegion r ∉ expr_names (ej_e j) → nc_st (ac_A (ej_out j)) r → nc_st (ac_A (ej_in j)) r
    | JPat j => ∀ r, NRegion r ∉ pat_names (pj_pat j) → nc_st (ac_A (pj_out j)) r → nc_st (ac_A (pj_in j)) r
    | _ => True
    end.

  Theorem nc_frame t : TValid DD FD t → ClauseComplete t → IsExpOrPat (tconcl t) → NcFrJ (tconcl t).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc Hep.
    assert (IHk : ∀ i k, ks !! i = Some k → IsExpOrPat (tconcl k) → NcFrJ (tconcl k)) by mk_IHk IH Hv Hcc.
    destruct (nc_view _ Hv Hep) as
      [lab0 ks0 Θ Γ Σ C A N U e τ A' N' U' Ht Hl Hn Hb HτN HN' HU' Hst Hocc
      |lab0 mid k0 k1 Θ Γ Σ C A N U x t1 e1 e2 τ A' N' U' Ω0 O0 Ω1 O1 Ht Hl Hc0 HΩ0 HO0 Hc1 HΩ1 HO1
      |lab0 k Θ Γ Σ C A N U l le e τ A' N' U' A1 N1 Ok Ht Hl Hck HOk Hfr HN1 HA1 Hup Hle
      |lab0 k Θ G A N U R τa e τ A' N' U' A1 A2 U2 Ok Ht Hl Hck HRn HA1 Hfr HOA HON HOU HA' HU'
      |lab0 ks0 s Θ G Ω v pats τ Ω' k0 Ω0 O0 Ht Hl Hr0 Hlen Hk0 Hc0 HΩ0 Hcl
      |lab0 k Θ s Γ Σ C Ω K bs e τ Ω' Ωb Ob Ht Hl Hfr Hbp Hck HΩb HOb];
      injection Ht as <- ->; unfold tconcl; simpl; rewrite Hl; simpl.
    - intros r _ Hr. by apply Hst.
    - intros r Hn Hr. destruct HΩ0 as (HA0 & _ & _), HO0 as (HM0 & _ & _), HΩ1 as (HM1 & _ & _), HO1 as (HO1 & _ & _).
      simpl in *.
      pose proof (IHk 0 k0 eq_refl ltac:(by rewrite Hc0)) as H0. rewrite Hc0 in H0.
      pose proof (IHk 1 k1 eq_refl ltac:(by rewrite Hc1)) as H1. rewrite Hc1 in H1. simpl in H0, H1.
      eapply nc_st_eq; [exact HA0|]. apply H0; [intros Hin; apply Hn; cbn [expr_names]; set_solver|].
      eapply nc_st_eq; [symmetry; exact HM0|]. eapply nc_st_eq; [exact HM1|]. apply H1.
      + intros Hin; apply Hn; cbn [expr_names]; set_solver.
      + eapply nc_st_eq; [symmetry; exact HO1|done].
    - intros r Hn Hr. pose proof (IHk 0 k eq_refl ltac:(by rewrite Hck)) as H. rewrite Hck in H. simpl in H.
      destruct HOk as (HOk & _ & _). simpl in HOk.
      assert (Hrne : r ≠ pos_region (loc_pos l)).
      { intros ->. apply Hn. set_solver. }
      destruct Hup as (_ & Hup & _). destruct (Hup r) as [?|?]; [|done|done]. apply H.
      + intros Hin. apply Hn. cbn [expr_names]. set_solver.
      + eapply nc_st_eq; [symmetry; exact HOk|done].
    - intros r Hn Hr. pose proof (IHk 0 k eq_refl ltac:(by rewrite Hck)) as H. rewrite Hck in H. simpl in H.
      assert (Hrne : r ≠ R) by (intros ->; apply Hn; cbn [expr_names]; set_solver).
      eapply nc_st_eq in Hr; [|exact HA']. apply nc_remove_st in Hr.
      eapply nc_st_eq in Hr; [|symmetry; exact HOA]. apply H in Hr; [|intros Hin; apply Hn; cbn [expr_names]; set_solver].
      eapply nc_st_eq in Hr; [|exact HA1]. by apply nc_st_ins in Hr as [? _].
    - intros r Hn Hr. destruct (nc_clause0 _ _ _ _ _ _ _ _ _ _ Hcc Hl Hr0 Hlen) as (p & k & Hp & Hk).
      destruct (Hcl 0 p k Hp Hk) as (Ωc & Oc & Hc & (HAc & _) & (HOc & _)).
      pose proof (IHk 1 k Hk ltac:(by rewrite Hc)) as H. rewrite Hc in H. simpl in H.
      eapply nc_st_eq; [exact HAc|]. apply H.
      + intros Hin. apply Hn. by eapply elem_of_case_names.
      + eapply nc_st_eq; [symmetry; exact HOc|done].
    - intros r Hn Hr. pose proof (IHk 0 k eq_refl ltac:(by rewrite Hck)) as H. rewrite Hck in H. simpl in H.
      destruct HΩb as (HAb & _ & _), HOb as (HOb & _ & _).
      eapply nc_st_eq; [exact HAb|]. apply H.
      + intros Hin. apply Hn. cbn [pat_names]. apply elem_of_app. by right.
      + eapply nc_st_eq; [symmetry; exact HOb|done].
  Qed.

  (** *** The atoms a derivation hands on (fact (a), its outputs) *)

  Definition NcA (bn : list Name) (Σ : LocSet) (Ω : AlCtx) (L : Atom) : Prop :=
    NAtom L ∈ bn ∨ NAtom L ∈ locset_names Σ ∨ OutOcc Ω (NAtom L).

  Lemma nc_a_up bn0 bn Σ Ω0 Ω L : (∀ n, n ∈ bn0 → n ∈ bn) → AlCtxEq Ω0 Ω → NcA bn0 Σ Ω0 L → NcA bn Σ Ω L.
  Proof.
    intros Hb He [H|[H|H]]; [left; by apply Hb|by right; left|right; right]. by eapply OutOcc_proper.
  Qed.

  (** T-Let's second premise, its [Σ] and inputs read through the first. *)
  Lemma nc_a_mid bn be2 Σ t1l Ω1 mid O0 Ω L :
    (∀ n, n ∈ be2 → n ∈ bn) → AlCtxEq Ω1 mid → AlCtxEq O0 mid →
    (OutOcc O0 (NAtom L) ∨ NAtom L ∈ loc_names t1l → NcA bn Σ Ω L) →
    NcA be2 (Σ ∪ {[t1l]}) Ω1 L → NcA bn Σ Ω L.
  Proof.
    intros Hb H1 H0 Hout [Hn|[Hs|Ho]].
    - left. by apply Hb.
    - apply nc_union_names in Hs as [Hs|Hs]; [by right; left|]. apply Hout. by right.
    - apply Hout. left. eapply OutOcc_proper; [|exact Ho]. etrans; [exact H1|by symmetry].
  Qed.

  Lemma nc_a_letloc be Σ A N U A1 N1 l L :
    (∀ x, x ∈ N1 → x ∈ N ∨ (loc_atom x = loc_atom l ∧ pos_region (loc_pos x) = pos_region (loc_pos l))) →
    (∀ La, AEnvOcc A1 (NAtom La) → AEnvOcc A (NAtom La) ∨ La = loc_atom l) →
    NcA be Σ (MkAlCtx A1 N1 U) L → NcA (NAtom (loc_atom l) :: be) Σ (MkAlCtx A N U) L.
  Proof.
    intros HN1 HA1 [Hb|[Hs|[Ho|[Ho|Ho]]]].
    - left. by right.
    - by right; left.
    - destruct (HA1 L Ho) as [H| ->]; [by right; right; left|left; by left].
    - simpl in Ho. apply atom_locset in Ho as (x & Hx & <-). destruct (HN1 x Hx) as [H|[H _]].
      + right; right; right; left. apply atom_locset. by exists x.
      + rewrite H. left. by left.
    - by right; right; right; right.
  Qed.

  Lemma nc_a_pat K bs e Σ Ω L :
    NcA (expr_binders e) (bind_locs Σ bs) Ω L → NcA (pat_binders_names (PClause K bs e)) Σ Ω L.
  Proof.
    intros [Hb|[Hs|Ho]].
    - left. by apply nc_pat_body.
    - apply nc_bind_names in Hs as [Hs|(b & Hb & Hn)]; [by right; left|left].
      apply atom_loc_names in Hn as ->. by apply nc_pat_binder.
    - by right; right.
  Qed.

  Local Ltac nc_cases Hv Hep Hl :=
    destruct (nc_view _ Hv Hep) as
      [lab0 ks0 Θ Γ Σ C A N U e τ A' N' U' Ht Hl Hn Hb HτN HN' HU' Hst Hocc
      |lab0 mid k0 k1 Θ Γ Σ C A N U x t1 e1 e2 τ A' N' U' Ω0 O0 Ω1 O1 Ht Hl Hc0 HΩ0 HO0 Hc1 HΩ1 HO1
      |lab0 k Θ Γ Σ C A N U l le e τ A' N' U' A1 N1 Ok Ht Hl Hck HOk Hfr HN1 HA1 Hup Hle
      |lab0 k Θ G A N U R τa e τ A' N' U' A1 A2 U2 Ok Ht Hl Hck HRn HA1 Hfr HOA HON HOU HA' HU'
      |lab0 ks0 s Θ G Ω v pats τ Ω' k0 Ω0 O0 Ht Hl Hr0 Hlen Hk0 Hc0 HΩ0 Hcl
      |lab0 k Θ s Γ Σ C Ω K bs e τ Ω' Ωb Ob Ht Hl Hfr Hbp Hck HΩb HOb];
      injection Ht as <- ->; unfold tconcl; cbn [rlabel]; rewrite Hl.

  Local Ltac nc_red := cbn [ej_e ej_in ej_out ej_ty ej_t tc_S tc_C tc_G pj_pat pj_ty pj_in pj_out pj_t pj_scrut ac_A ac_N ac_U].

  Definition NcAOJ (J : Judg) : Prop :=
    match J with
    | JExp j => ∀ L, OutOcc (ej_out j) (NAtom L) ∨ NAtom L ∈ lty_names (ej_t j) →
        NcA (expr_binders (ej_e j)) (tc_S (ej_ty j)) (ej_in j) L
    | JPat j => ∀ L, OutOcc (pj_out j) (NAtom L) ∨ NAtom L ∈ lty_names (pj_t j) →
        NcA (pat_binders_names (pj_pat j)) (tc_S (pj_ty j)) (pj_in j) L
    | _ => True
    end.

  Theorem nc_atom_out t : TValid DD FD t → ClauseComplete t → IsExpOrPat (tconcl t) → NcAOJ (tconcl t).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc Hep.
    assert (IHk : ∀ i k, ks !! i = Some k → IsExpOrPat (tconcl k) → NcAOJ (tconcl k)) by mk_IHk IH Hv Hcc.
    nc_cases Hv Hep Hl; unfold NcAOJ; nc_red.
    - (* value, constructor, call *)
      assert (Hloc : ∀ L, NAtom L ∈ lty_names τ → NcA (expr_binders e) Σ (MkAlCtx A N U) L).
      { intros L H. destruct HτN as [HS|HS].
        - right; left. by eapply nc_loc_in.
        - right; right; right; left. by eapply nc_loc_in. }
      intros L [[H|[H|H]]|H]; simpl in H; [|right; right; right; left; by eapply nc_names_mono| |by apply Hloc].
      + destruct (Hocc L H) as [H'| ->]; [by right; right; left|]. apply Hloc. by left.
      + apply elem_of_locset_names in H as (x & Hx & Hn').
        destruct (HU' x Hx) as [Hx'| ->]; [right; right; right; right; simpl; by eapply nc_loc_in|by apply Hloc].
    - (* T-Let *)
      pose proof (IHk 0 k0 eq_refl ltac:(by rewrite Hc0)) as H0. rewrite Hc0 in H0.
      pose proof (IHk 1 k1 eq_refl ltac:(by rewrite Hc1)) as H1. rewrite Hc1 in H1. simpl in H0, H1.
      intros L Hout.
      assert (Hup0 : ∀ bn, (∀ n, n ∈ expr_binders e1 → n ∈ bn) →
                OutOcc O0 (NAtom L) ∨ NAtom L ∈ loc_names (lty_loc t1) → NcA bn Σ (MkAlCtx A N U) L).
      { intros bn Hsub H. eapply nc_a_up; [exact Hsub|exact HΩ0|]. by apply H0. }
      assert (Hin1 : NcA (expr_binders e2) (Σ ∪ {[lty_loc t1]}) Ω1 L).
      { apply H1. destruct Hout as [Ho|Ho]; [left|by right]. eapply OutOcc_proper; [symmetry; exact HO1|exact Ho]. }
      eapply nc_a_mid; [|exact HΩ1|exact HO0| |exact Hin1].
      + cbn [expr_binders]. set_solver.
      + intros H. apply Hup0; [cbn [expr_binders]; set_solver|exact H].
    - (* letloc *)
      pose proof (IHk 0 k eq_refl ltac:(by rewrite Hck)) as H. rewrite Hck in H. simpl in H.
      intros L Hout. cbn [expr_binders]. eapply nc_a_letloc; [exact HN1|exact HA1|]. apply H.
      destruct Hout as [Ho|Ho]; [left|by right]. eapply OutOcc_proper; [symmetry; exact HOk|exact Ho].
    - (* T-LetRegion *)
      pose proof (IHk 0 k eq_refl ltac:(by rewrite Hck)) as H. rewrite Hck in H. simpl in H.
      intros L Hout.
      assert (Hin : NcA (expr_binders e) (tc_S G) (MkAlCtx A1 N U) L).
      { apply H. destruct Hout as [[Ho|[Ho|Ho]]|Ho]; simpl in Ho; [left| |left|by right].
        - left. apply (AEnvOcc_proper _ _ _ HOA). apply (AEnvOcc_proper _ _ _ HA') in Ho.
          unfold a_remove in Ho. by eapply AEnvOcc_delete_sub.
        - left; right; left. by rewrite HON.
        - right; right. rewrite HOU. subst U'. eapply nc_names_mono; [|exact Ho].
          intros x Hx. by apply elem_of_filter in Hx as [_ ?]. }
      destruct Hin as [Hb|[Hs|[Ho|Ho]]].
      + left. cbn [expr_binders]. by right.
      + by right; left.
      + right; right; left. apply (AEnvOcc_proper _ _ _ HA1) in Ho. by eapply nc_occ_ins.
      + by right; right; right.
    - (* T-Case *)
      intros L Hout. destruct (nc_clause0 _ _ _ _ _ _ _ _ _ _ Hcc Hl Hr0 Hlen) as (p & k & Hp & Hk).
      destruct (Hcl 0 p k Hp Hk) as (Ωc & Oc & Hc & HΩc & HOc).
      pose proof (IHk 1 k Hk ltac:(by rewrite Hc)) as H. rewrite Hc in H. simpl in H.
      eapply nc_a_up; [|exact HΩc|apply H].
      + intros n Hn. by eapply nc_case_binders.
      + destruct Hout as [Ho|Ho]; [left|by right]. eapply OutOcc_proper; [symmetry; exact HOc|exact Ho].
    - (* T-Pattern *)
      pose proof (IHk 0 k eq_refl ltac:(by rewrite Hck)) as H. rewrite Hck in H. simpl in H.
      intros L Hout. eapply nc_a_up; [intros n Hn; exact Hn|exact HΩb|]. apply nc_a_pat, H.
      destruct Hout as [Ho|Ho]; [left|by right]. eapply OutOcc_proper; [symmetry; exact HOb|exact Ho].
  Qed.

  (** *** The regions a derivation hands on (fact (b), its outputs) *)

  Definition NcR (bn : list Name) (Σ : LocSet) (Ω : AlCtx) (Ao : AEnv) (r : Region) : Prop :=
    NRegion r ∈ bn ∨ NRegion r ∈ locset_names Σ ∨ NRegion r ∈ locset_names (ac_N Ω) ∨
    NRegion r ∈ locset_names (ac_U Ω) ∨ nc_st (ac_A Ω) r ∨ nc_st Ao r.

  Lemma nc_r_up bn0 bn Σ Ω0 Ω Ao0 Ao r : (∀ n, n ∈ bn0 → n ∈ bn) → AlCtxEq Ω0 Ω → (nc_st Ao0 r → nc_st Ao r) →
    NcR bn0 Σ Ω0 Ao0 r → NcR bn Σ Ω Ao r.
  Proof.
    intros Hb (HA & HN & HU) Ho [H|[H|[H|[H|[H|H]]]]].
    - left. by apply Hb.
    - by right; left.
    - right; right; left. by rewrite <-HN.
    - right; right; right; left. by rewrite <-HU.
    - right; right; right; right; left. by eapply nc_st_eq.
    - do 5 right. by apply Ho.
  Qed.

  (** T-Let's second premise, read through the first. *)
  Lemma nc_r_mid bn be2 Σ t1l Ω1 mid O0 Ω Ao1 Ao r :
    (∀ n, n ∈ be2 → n ∈ bn) → AlCtxEq Ω1 mid → AlCtxEq O0 mid → (nc_st (ac_A Ω1) r → nc_st Ao r) →
    (nc_st Ao1 r → nc_st Ao r) →
    (NRegion r ∈ locset_names (ac_N O0) ∨ NRegion r ∈ locset_names (ac_U O0) ∨ NRegion r ∈ loc_names t1l →
       NcR bn Σ Ω Ao r) →
    NcR be2 (Σ ∪ {[t1l]}) Ω1 Ao1 r → NcR bn Σ Ω Ao r.
  Proof.
    intros Hb (H1A & H1N & H1U) (H0A & H0N & H0U) Hst Hst1 Hout [Hn|[Hs|[Ho|[Ho|[Ho|Ho]]]]].
    - left. by apply Hb.
    - apply nc_union_names in Hs as [Hs|Hs]; [by right; left|]. apply Hout. by right; right.
    - apply Hout. left. by rewrite H0N, <-H1N.
    - apply Hout. right; left. by rewrite H0U, <-H1U.
    - do 5 right. by apply Hst.
    - do 5 right. by apply Hst1.
  Qed.

  Lemma nc_r_letloc be Σ A N U A1 N1 l Ao r :
    (∀ x, x ∈ N1 → x ∈ N ∨ (loc_atom x = loc_atom l ∧ pos_region (loc_pos x) = pos_region (loc_pos l))) →
    NcUp A A1 (pos_region (loc_pos l)) → (nc_st A1 (pos_region (loc_pos l)) → nc_st Ao (pos_region (loc_pos l))) →
    NcR be Σ (MkAlCtx A1 N1 U) Ao r → NcR (NAtom (loc_atom l) :: be) Σ (MkAlCtx A N U) Ao r.
  Proof.
    intros HN1 (Hs1 & Hup & _) Hout [Hb|[Hs|[Ho|[Ho|[Ho|Ho]]]]].
    - left. by right.
    - by right; left.
    - simpl in Ho. apply region_locset in Ho as (x & Hx & <-). destruct (HN1 x Hx) as [H|[_ H]].
      + right; right; left. apply region_locset. by exists x.
      + rewrite H. do 5 right. by apply Hout.
    - by right; right; right; left.
    - simpl in Ho. destruct (Hup r Ho) as [H| ->]; [by right; right; right; right; left|do 5 right; by apply Hout].
    - by do 5 right.
  Qed.

  Lemma nc_r_letregion be Σ A N U A1 R Ok Ao r :
    AEnvEq A1 (<[R := Unstarted]> A) → (∀ r', r' ≠ R → nc_st Ok r' → nc_st Ao r') →
    NcR be Σ (MkAlCtx A1 N U) Ok r → NcR (NRegion R :: be) Σ (MkAlCtx A N U) Ao r.
  Proof.
    intros HA1 Hout [Hb|[Hs|[Ho|[Ho|[Ho|Ho]]]]].
    - left. by right.
    - by right; left.
    - by right; right; left.
    - by right; right; right; left.
    - simpl in Ho. eapply nc_st_eq in Ho; [|exact HA1]. apply nc_st_ins in Ho as [Ho _]. by do 4 right; left.
    - destruct (decide (r = R)) as [->|Hne]; [left; by left|]. do 5 right. by apply Hout.
  Qed.

  Lemma nc_r_pat K bs e Σ Ω Ao s r :
    (∀ b, b ∈ bs → pos_region (loc_pos (lty_loc b.2)) = pos_region (loc_pos (lty_loc s))) →
    NcR (expr_binders e) (bind_locs Σ bs) Ω Ao r →
    NcR (pat_binders_names (PClause K bs e)) Σ Ω Ao r ∨ NRegion r ∈ lty_names s.
  Proof.
    intros Hbp [Hb|[Hs|Ho]].
    - left; left. by apply nc_pat_body.
    - apply nc_bind_names in Hs as [Hs|(b & Hb & Hn)]; [by left; right; left|right].
      apply region_loc_names in Hn as ->. rewrite (Hbp b Hb). by apply region_loc_names.
    - left; right; by right.
  Qed.

  Definition NcROJ (J : Judg) : Prop :=
    match J with
    | JExp j => ∀ r, NRegion r ∈ locset_names (ac_N (ej_out j)) ∨ NRegion r ∈ locset_names (ac_U (ej_out j)) ∨
          NRegion r ∈ lty_names (ej_t j) →
        NcR (expr_binders (ej_e j)) (tc_S (ej_ty j)) (ej_in j) (ac_A (ej_out j)) r
    | JPat j => ∀ r, NRegion r ∈ locset_names (ac_N (pj_out j)) ∨ NRegion r ∈ locset_names (ac_U (pj_out j)) ∨
          NRegion r ∈ lty_names (pj_t j) →
        NcR (pat_binders_names (pj_pat j)) (tc_S (pj_ty j)) (pj_in j) (ac_A (pj_out j)) r ∨
        NRegion r ∈ lty_names (pj_scrut j)
    | _ => True
    end.

  Theorem nc_reg_out t : TValid DD FD t → ClauseComplete t → IsExpOrPat (tconcl t) → NcROJ (tconcl t).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc Hep.
    assert (IHk : ∀ i k, ks !! i = Some k → IsExpOrPat (tconcl k) → NcROJ (tconcl k)) by mk_IHk IH Hv Hcc.
    assert (Hok : ∀ i k, ks !! i = Some k → TValid DD FD k ∧ ClauseComplete k).
    { intros i k Hk. by eapply child_ok. }
    nc_cases Hv Hep Hl; unfold NcROJ; nc_red.
    - assert (Hloc : ∀ r, NRegion r ∈ lty_names τ → NcR (expr_binders e) Σ (MkAlCtx A N U) A' r).
      { intros r H. destruct HτN as [HS|HS].
        - right; left. by eapply nc_loc_in.
        - right; right; left. by eapply nc_loc_in. }
      intros r [H|[H|H]]; [right; right; left; simpl; by eapply nc_names_mono| |by apply Hloc].
      apply elem_of_locset_names in H as (x & Hx & Hn').
      destruct (HU' x Hx) as [Hx'| ->]; [right; right; right; left; simpl; by eapply nc_loc_in|by apply Hloc].
    - pose proof (IHk 0 k0 eq_refl ltac:(by rewrite Hc0)) as H0. rewrite Hc0 in H0.
      pose proof (IHk 1 k1 eq_refl ltac:(by rewrite Hc1)) as H1. rewrite Hc1 in H1. simpl in H0, H1.
      destruct (Hok 1 k1 eq_refl) as [Hv1 Hcc1].
      assert (HstO : ∀ r, nc_st (ac_A O1) r → nc_st A' r).
      { intros r Hr. eapply nc_st_eq; [apply HO1|exact Hr]. }
      assert (Hst1 : ∀ r, nc_st (ac_A Ω1) r → nc_st A' r).
      { intros r Hr. apply HstO. by eapply nc_st_out. }
      assert (HO0' : ∀ r, nc_st (ac_A O0) r → nc_st A' r).
      { intros r Hr. apply Hst1. eapply nc_st_eq; [symmetry; apply HΩ1|]. eapply nc_st_eq; [apply HO0|exact Hr]. }
      intros r Hout.
      eapply nc_r_mid; [|exact HΩ1|exact HO0|apply Hst1|apply HstO| |apply H1].
      + cbn [expr_binders]. set_solver.
      + intros H. eapply nc_r_up; [|exact HΩ0|apply HO0'|apply H0; exact H]. cbn [expr_binders]. set_solver.
      + destruct HO1 as (_ & HN & HU). simpl in HN, HU. rewrite HN, HU. exact Hout.
    - pose proof (IHk 0 k eq_refl ltac:(by rewrite Hck)) as H. rewrite Hck in H. simpl in H.
      destruct (Hok 0 k eq_refl) as [Hvk Hcck].
      assert (HstO : ∀ r, nc_st (ac_A Ok) r → nc_st A' r).
      { intros r Hr. eapply nc_st_eq; [apply HOk|exact Hr]. }
      intros r Hout. cbn [expr_binders]. eapply nc_r_letloc; [exact HN1|exact Hup| |].
      + intros Hr. apply HstO. eapply (nc_st_out k _ _ (MkAlCtx A1 N1 U)); [exact Hvk|exact Hcck|exact Hck|exact Hr].
      + eapply nc_r_up; [intros n Hn; exact Hn|reflexivity|apply HstO|]. apply H.
        destruct HOk as (_ & HN & HU). simpl in HN, HU. rewrite HN, HU. exact Hout.
    - pose proof (IHk 0 k eq_refl ltac:(by rewrite Hck)) as H. rewrite Hck in H. simpl in H.
      intros r Hout. cbn [expr_binders]. eapply nc_r_letregion; [exact HA1| |apply H].
      + intros r' Hne Hr'. eapply nc_st_eq; [symmetry; exact HA'|]. apply nc_st_remove; [|done].
        eapply nc_st_eq; [exact HOA|exact Hr'].
      + destruct Hout as [Ho|[Ho|Ho]]; [left|right; left|by right; right].
        * by rewrite HON.
        * rewrite HOU. subst U'. eapply nc_names_mono; [|exact Ho]. intros x Hx. by apply elem_of_filter in Hx as [_ ?].
    - intros r Hout. destruct (nc_clause0 _ _ _ _ _ _ _ _ _ _ Hcc Hl Hr0 Hlen) as (p & k & Hp & Hk).
      destruct (Hcl 0 p k Hp Hk) as (Ωc & Oc & Hc & HΩc & HOc).
      pose proof (IHk 1 k Hk ltac:(by rewrite Hc)) as H. rewrite Hc in H. simpl in H.
      destruct (H r) as [Hr|Hr].
      + destruct HOc as (_ & HN & HU). rewrite HN, HU. exact Hout.
      + eapply nc_r_up; [|exact HΩc| |exact Hr].
        * intros n Hn. by eapply nc_case_binders.
        * intros Hs. eapply nc_st_eq; [apply HOc|exact Hs].
      + right; left. destruct (Hok 0 k0 Hk0) as [Hv0 _].
        destruct (nc_val _ _ _ _ _ _ _ Hv0 Hc0) as (HS & _). by eapply nc_loc_in.
    - pose proof (IHk 0 k eq_refl ltac:(by rewrite Hck)) as H. rewrite Hck in H. simpl in H.
      intros r Hout. destruct (nc_r_pat K bs e Σ Ωb (ac_A Ob) s r Hbp) as [Hr|Hr].
      + apply H. destruct HOb as (_ & HN & HU). rewrite HN, HU. exact Hout.
      + left. eapply nc_r_up; [intros n Hn; exact Hn|exact HΩb| |exact Hr].
        intros Hs. eapply nc_st_eq; [apply HOb|exact Hs].
      + by right.
  Qed.

  (** *** Fact (a): where the subject's atoms come from *)

  Definition NcAJ (J : Judg) : Prop :=
    match J with
    | JExp j => ∀ L, NAtom L ∈ expr_names (ej_e j) → NcA (expr_binders (ej_e j)) (tc_S (ej_ty j)) (ej_in j) L
    | JPat j => ∀ L, NAtom L ∈ pat_names (pj_pat j) → NcA (pat_binders_names (pj_pat j)) (tc_S (pj_ty j)) (pj_in j) L
    | _ => True
    end.

  Theorem nc_atoms t : TValid DD FD t → ClauseComplete t → IsExpOrPat (tconcl t) → NcAJ (tconcl t).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc Hep.
    assert (IHk : ∀ i k, ks !! i = Some k → IsExpOrPat (tconcl k) → NcAJ (tconcl k)) by mk_IHk IH Hv Hcc.
    assert (Hok : ∀ i k, ks !! i = Some k → TValid DD FD k ∧ ClauseComplete k).
    { intros i k Hk. by eapply child_ok. }
    nc_cases Hv Hep Hl; unfold NcAJ; nc_red.
    - intros L Hin. destruct (Hn (NAtom L) I Hin) as [H|H]; [by right; left|by right; right; right; left].
    - pose proof (IHk 0 k0 eq_refl ltac:(by rewrite Hc0)) as H0. rewrite Hc0 in H0.
      pose proof (IHk 1 k1 eq_refl ltac:(by rewrite Hc1)) as H1. rewrite Hc1 in H1. simpl in H0, H1.
      destruct (Hok 0 k0 eq_refl) as [Hv0 Hcc0].
      pose proof (nc_atom_out k0 Hv0 Hcc0 ltac:(by rewrite Hc0)) as Ho0. rewrite Hc0 in Ho0. simpl in Ho0.
      intros L Hin.
      assert (Hup0 : (OutOcc O0 (NAtom L) ∨ NAtom L ∈ loc_names (lty_loc t1)) →
                NcA (expr_binders (ELet x t1 e1 e2)) Σ (MkAlCtx A N U) L).
      { intros H. eapply nc_a_up; [|exact HΩ0|by apply Ho0]. cbn [expr_binders]. set_solver. }
      cbn [expr_names] in Hin. apply elem_of_cons in Hin as [Hin|Hin]; [discriminate|].
      apply elem_of_app in Hin as [Hin|Hin]; [apply Hup0; by right|].
      apply elem_of_app in Hin as [Hin|Hin].
      + eapply nc_a_up; [|exact HΩ0|by apply H0]. cbn [expr_binders]. set_solver.
      + eapply nc_a_mid; [|exact HΩ1|exact HO0|exact Hup0|by apply H1]. cbn [expr_binders]. set_solver.
    - pose proof (IHk 0 k eq_refl ltac:(by rewrite Hck)) as H. rewrite Hck in H. simpl in H.
      intros L Hin. cbn [expr_names] in Hin. apply elem_of_app in Hin as [Hin|Hin].
      + apply atom_loc_names in Hin as ->. left. cbn [expr_binders]. by left.
      + apply elem_of_app in Hin as [Hin|Hin].
        * destruct (Hle (NAtom L) I Hin) as [?|[Hs|Hs]]; [discriminate|by right; left|by right; right; right; left].
        * cbn [expr_binders]. eapply nc_a_letloc; [exact HN1|exact HA1|by apply H].
    - pose proof (IHk 0 k eq_refl ltac:(by rewrite Hck)) as H. rewrite Hck in H. simpl in H.
      intros L Hin. cbn [expr_names] in Hin. apply elem_of_cons in Hin as [Hin|Hin]; [discriminate|].
      destruct (H L Hin) as [Hb|[Hs|[Ho|Ho]]].
      + left. cbn [expr_binders]. by right.
      + by right; left.
      + right; right; left. apply (AEnvOcc_proper _ _ _ HA1) in Ho. by eapply nc_occ_ins.
      + by right; right; right.
    - intros L Hin. apply nc_case_names_inv in Hin as [Hin|(i & p & Hp & Hin)].
      + destruct (Hok 0 k0 Hk0) as [Hv0 _]. destruct (nc_val _ _ _ _ _ _ _ Hv0 Hc0) as (_ & _ & Hnn).
        right; left. by apply Hnn.
      + destruct (nc_clause_at _ _ _ _ Hlen Hp) as [k Hk].
        destruct (Hcl i p k Hp Hk) as (Ωc & Oc & Hc & HΩc & _).
        pose proof (IHk (S i) k Hk ltac:(by rewrite Hc)) as H. rewrite Hc in H. simpl in H.
        eapply nc_a_up; [|exact HΩc|by apply H]. intros n Hn. by eapply nc_case_binders.
    - pose proof (IHk 0 k eq_refl ltac:(by rewrite Hck)) as H. rewrite Hck in H. simpl in H.
      intros L Hin. apply nc_pat_names in Hin as [Hin|(b & Hb & [Heq|Heq])]; [|discriminate|].
      + eapply nc_a_up; [intros n Hn; exact Hn|exact HΩb|]. apply nc_a_pat. by apply H.
      + left. apply atom_loc_names in Heq as ->. by apply nc_pat_binder.
  Qed.

  (** *** Fact (b): where the subject's regions come from *)

  Definition NcRJ (J : Judg) : Prop :=
    match J with
    | JExp j => ∀ r, NRegion r ∈ expr_names (ej_e j) →
        NcR (expr_binders (ej_e j)) (tc_S (ej_ty j)) (ej_in j) (ac_A (ej_out j)) r
    | JPat j => ∀ r, NRegion r ∈ pat_names (pj_pat j) →
        NcR (pat_binders_names (pj_pat j)) (tc_S (pj_ty j)) (pj_in j) (ac_A (pj_out j)) r ∨
        NRegion r ∈ lty_names (pj_scrut j)
    | _ => True
    end.

  Theorem nc_regions t : TValid DD FD t → ClauseComplete t → IsExpOrPat (tconcl t) → NcRJ (tconcl t).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc Hep.
    assert (IHk : ∀ i k, ks !! i = Some k → IsExpOrPat (tconcl k) → NcRJ (tconcl k)) by mk_IHk IH Hv Hcc.
    assert (Hok : ∀ i k, ks !! i = Some k → TValid DD FD k ∧ ClauseComplete k).
    { intros i k Hk. by eapply child_ok. }
    nc_cases Hv Hep Hl; unfold NcRJ; nc_red.
    - intros r Hin. destruct (Hn (NRegion r) I Hin) as [H|H]; [by right; left|by right; right; left].
    - pose proof (IHk 0 k0 eq_refl ltac:(by rewrite Hc0)) as H0. rewrite Hc0 in H0.
      pose proof (IHk 1 k1 eq_refl ltac:(by rewrite Hc1)) as H1. rewrite Hc1 in H1. simpl in H0, H1.
      destruct (Hok 0 k0 eq_refl) as [Hv0 Hcc0]. destruct (Hok 1 k1 eq_refl) as [Hv1 Hcc1].
      pose proof (nc_reg_out k0 Hv0 Hcc0 ltac:(by rewrite Hc0)) as Ho0. rewrite Hc0 in Ho0. simpl in Ho0.
      assert (HstO : ∀ r, nc_st (ac_A O1) r → nc_st A' r).
      { intros r Hr. eapply nc_st_eq; [apply HO1|exact Hr]. }
      assert (Hst1 : ∀ r, nc_st (ac_A Ω1) r → nc_st A' r).
      { intros r Hr. apply HstO. by eapply nc_st_out. }
      assert (HO0' : ∀ r, nc_st (ac_A O0) r → nc_st A' r).
      { intros r Hr. apply Hst1. eapply nc_st_eq; [symmetry; apply HΩ1|]. eapply nc_st_eq; [apply HO0|exact Hr]. }
      intros r Hin.
      assert (Hup0 : NRegion r ∈ locset_names (ac_N O0) ∨ NRegion r ∈ locset_names (ac_U O0) ∨
                NRegion r ∈ loc_names (lty_loc t1) → NcR (expr_binders (ELet x t1 e1 e2)) Σ (MkAlCtx A N U) A' r).
      { intros H. eapply nc_r_up; [|exact HΩ0|apply HO0'|by apply Ho0]. cbn [expr_binders]. set_solver. }
      cbn [expr_names] in Hin. apply elem_of_cons in Hin as [Hin|Hin]; [discriminate|].
      apply elem_of_app in Hin as [Hin|Hin]; [apply Hup0; by right; right|].
      apply elem_of_app in Hin as [Hin|Hin].
      + eapply nc_r_up; [|exact HΩ0|apply HO0'|by apply H0]. cbn [expr_binders]. set_solver.
      + eapply nc_r_mid; [|exact HΩ1|exact HO0|apply Hst1|apply HstO|exact Hup0|by apply H1].
        cbn [expr_binders]. set_solver.
    - pose proof (IHk 0 k eq_refl ltac:(by rewrite Hck)) as H. rewrite Hck in H. simpl in H.
      destruct (Hok 0 k eq_refl) as [Hvk Hcck].
      assert (HstO : ∀ r, nc_st (ac_A Ok) r → nc_st A' r).
      { intros r Hr. eapply nc_st_eq; [apply HOk|exact Hr]. }
      assert (Hst1 : nc_st A1 (pos_region (loc_pos l)) → nc_st A' (pos_region (loc_pos l))).
      { intros Hr. apply HstO. eapply (nc_st_out k _ _ (MkAlCtx A1 N1 U)); [exact Hvk|exact Hcck|exact Hck|exact Hr]. }
      assert (Hown : NcR (expr_binders (ELetLoc l le e)) Σ (MkAlCtx A N U) A' (pos_region (loc_pos l))).
      { do 5 right. apply Hst1. apply Hup. }
      intros r Hin. cbn [expr_names] in Hin. apply elem_of_app in Hin as [Hin|Hin].
      + apply region_loc_names in Hin as ->. exact Hown.
      + apply elem_of_app in Hin as [Hin|Hin].
        * destruct (Hle (NRegion r) I Hin) as [Heq|[Hs|Hs]]; [|by right; left|by right; right; left].
          injection Heq as ->. exact Hown.
        * cbn [expr_binders]. eapply nc_r_letloc; [exact HN1|exact Hup|exact Hst1|].
          eapply nc_r_up; [intros n Hn; exact Hn|reflexivity|apply HstO|by apply H].
    - pose proof (IHk 0 k eq_refl ltac:(by rewrite Hck)) as H. rewrite Hck in H. simpl in H.
      intros r Hin. cbn [expr_names] in Hin. apply elem_of_cons in Hin as [Hin|Hin].
      + injection Hin as ->. left. cbn [expr_binders]. by left.
      + cbn [expr_binders]. eapply nc_r_letregion; [exact HA1| |by apply H].
        intros r' Hne Hr'. eapply nc_st_eq; [symmetry; exact HA'|]. apply nc_st_remove; [|done].
        eapply nc_st_eq; [exact HOA|exact Hr'].
    - destruct (Hok 0 k0 Hk0) as [Hv0 _]. destruct (nc_val _ _ _ _ _ _ _ Hv0 Hc0) as (HS & _ & Hnn).
      intros r Hin. apply nc_case_names_inv in Hin as [Hin|(i & p & Hp & Hin)].
      + right; left. by apply Hnn.
      + destruct (nc_clause_at _ _ _ _ Hlen Hp) as [k Hk].
        destruct (Hcl i p k Hp Hk) as (Ωc & Oc & Hc & HΩc & HOc).
        pose proof (IHk (S i) k Hk ltac:(by rewrite Hc)) as H. rewrite Hc in H. simpl in H.
        destruct (H r Hin) as [Hr|Hr].
        * eapply nc_r_up; [|exact HΩc| |exact Hr].
          -- intros n Hn. by eapply nc_case_binders.
          -- intros Hs. eapply nc_st_eq; [apply HOc|exact Hs].
        * right; left. by eapply nc_loc_in.
    - pose proof (IHk 0 k eq_refl ltac:(by rewrite Hck)) as H. rewrite Hck in H. simpl in H.
      intros r Hin. apply nc_pat_names in Hin as [Hin|(b & Hb & [Heq|Heq])]; [|discriminate|].
      + destruct (nc_r_pat K bs e Σ Ωb (ac_A Ob) s r Hbp) as [Hr|Hr]; [by apply H| |by right].
        left. eapply nc_r_up; [intros n Hn; exact Hn|exact HΩb| |exact Hr].
        intros Hs. eapply nc_st_eq; [apply HOb|exact Hs].
      + right. apply region_loc_names in Heq as ->. rewrite (Hbp b Hb). by apply region_loc_names.
  Qed.
End along.

(** ** What the store invariant holds *)

Section store.
  Context {DD : Decls} {Θ : Theta} {M : MEnv} {S : Store}.

  Lemma nc_mres l c n : MRes DD Θ M l c → n ∈ loc_names l → n ∈ menv_names M.
  Proof.
    intros (π0 & π1 & τR & τ0 & c0 & Hk & _) Hn. apply elem_of_menv_names.
    exists (MkLoc (loc_atom l) (MkPos (pos_region (loc_pos l)) π0)), c0. split; [done|].
    apply elem_of_loc_names in Hn as [-> | ->]; apply elem_of_loc_names; [by left|by right].
  Qed.

  Lemma nc_m_set (X : LocSet) n : (∀ l, l ∈ X → ∃ c, MRes DD Θ M l c) → n ∈ locset_names X → n ∈ menv_names M.
  Proof.
    intros H (l & Hl & Hn)%elem_of_locset_names. destruct (H l Hl) as [c Hc]. by eapply nc_mres.
  Qed.

  (** awf:entry, at a family's value. *)
  Lemma nc_m_entry A N R f π L :
    AllocWF DD Θ S M A N → AOfSort DD Θ A → A !! R = Some (Started f) → f π = Some L →
    NAtom L ∈ menv_names M ∧ NRegion R ∈ menv_names M.
  Proof.
    intros [_ Hent] Hsort Hs Hf. destruct (Hsort R f Hs) as (τR & HΘ & Hdom).
    assert (Hp : PathOf DD τR π) by (apply Hdom; by exists L).
    destruct (Hent R π (MkLoc L (MkPos R π))) as (c & τ & Hm & _).
    { exists τR. split_and!; [done|done|]. right. by exists f, L. }
    split; (eapply nc_mres; [exact Hm|]); apply elem_of_loc_names; [by left|by right].
  Qed.

  Lemma nc_m_atom A N L : AllocWF DD Θ S M A N → AOfSort DD Θ A → AEnvOcc A (NAtom L) → NAtom L ∈ menv_names M.
  Proof.
    intros Ha Hsort (R & s & Hs & [Ho|Ho]); [discriminate|]. destruct s as [|f]; [done|].
    destruct Ho as (π & L' & Hf & [= ->]). by destruct (nc_m_entry _ _ _ _ _ _ Ha Hsort Hs Hf).
  Qed.

  (** A started family has a value at the region's root ([AOfSort]). *)
  Lemma nc_m_st A N r : AllocWF DD Θ S M A N → AOfSort DD Θ A → nc_st A r → NRegion r ∈ menv_names M.
  Proof.
    intros Ha Hsort [f Hs]. destruct (Hsort r f Hs) as (τR & _ & Hdom).
    destruct (proj2 (Hdom []) (PathOf_nil _ _)) as [L Hf]. by destruct (nc_m_entry _ _ _ _ _ _ Ha Hsort Hs Hf).
  Qed.
End store.

(** ** lem:name-census *)

(** At a valid, clause-complete derivation of [case v of pats], with
    [StoreWF] at the judgment's own components, [A] of its sort and [Γ]'s
    locations in [Σ]. [⊢wfdecl] is not needed, and neither is the
    scrutinee's being a location value. *)
Theorem lem_name_census DD FD t Θ G Ω v pats τ Ω' M S :
  TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω (ECase v pats) τ Ω') →
  StoreWF DD Θ (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) M S →
  AOfSort DD Θ (ac_A Ω) →
  (∀ y s, tc_G G !! y = Some s → lty_loc s ∈ tc_S G) →
  ∀ j p, pats !! j = Some p →
    (∀ a, StaticOcc G Ω (NAtom a) → NAtom a ∈ pat_names p → NAtom a ∈ menv_names M) ∧
    (∀ r, StaticOcc G Ω (NRegion r) → NRegion r ∈ pat_names p →
       NRegion r ∈ menv_names M ∨
       ((∀ i q, pats !! i = Some q → NRegion r ∈ pat_names q) ∧
        (∃ g, ac_A Ω' !! r = Some (Started g)) ∧ ¬ ∃ f, ac_A Ω !! r = Some (Started f))).
Proof.
  intros Hv Hcc Hc Hswf Hsort HΓ j p Hp.
  destruct Hswf as (Hcomp & _ & Halloc & Hnur & Hwalk & _).
  assert (HS : ∀ n, n ∈ locset_names (tc_S G) → n ∈ menv_names M).
  { intros n. apply (nc_m_set (DD := DD) (Θ := Θ)). intros l Hl. destruct (Hcomp l Hl) as (c & Hm & _). by exists c. }
  assert (HN : ∀ n, n ∈ locset_names (ac_N Ω) → n ∈ menv_names M).
  { intros n. apply (nc_m_set (DD := DD) (Θ := Θ)). intros l Hl. destruct (Hnur l Hl) as (c & Hm & _). by exists c. }
  assert (HU : ∀ n, n ∈ locset_names (ac_U Ω) → n ∈ menv_names M).
  { intros n. apply (nc_m_set (DD := DD) (Θ := Θ)). intros l Hl. destruct (Hwalk l Hl) as (c & Hm & _). by exists c. }
  assert (HG : ∀ n, nc_ob n → n ∈ tenv_names (tc_G G) → n ∈ menv_names M).
  { intros n Ho (y & u & Hy & [->|Hn])%elem_of_tenv_names; [done|]. apply HS. eapply nc_loc_in; [|exact Hn]. by eapply HΓ. }
  destruct (tinv_case _ _ _ _ _ _ _ _ Hv Hc) as (s & ks & -> & _ & Hlen & (k0 & Hk0 & Hv0 & Hp0) & Hcl).
  apply ExpPrem_inv in Hp0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & _).
  destruct (nc_val _ _ _ _ _ _ _ Hv0 Hc0) as (Hs0 & _).
  (* the clauses' judgments *)
  assert (Hclause : ∀ i q, pats !! i = Some q → ∃ k Ωc Oc, TValid DD FD k ∧ ClauseComplete k ∧
            tconcl k = JPat (MkPJ Θ s G Ωc q τ Oc) ∧ AlCtxEq Ωc Ω ∧ AlCtxEq Oc Ω').
  { intros i q Hq. destruct (nc_clause_at _ _ _ _ Hlen Hq) as [k Hk].
    destruct (Hcl i q k Hq Hk) as (Hvk & Hpp).
    apply PatPrem_inv in Hpp as (Gc & Ac & Nc & Uc & Oc & Hcc' & <- & HA2 & HNc & HUc & HO).
    exists k, (MkAlCtx Ac Nc Uc), Oc. split_and!; [done|by eapply ClauseComplete_child|exact Hcc'| |by symmetry].
    subst. split_and!; [by symmetry|done|done]. }
  destruct (Hclause j p Hp) as (k & Ωc & Oc & Hvk & Hcck & Hck & HΩc & HOc).
  pose proof (nc_fresh k Hvk Hcck ltac:(by rewrite Hck)) as Hf. rewrite Hck in Hf. simpl in Hf.
  split.
  - intros a Hst Hn. destruct Hst as [H|[H|[H|[H|[H|H]]]]].
    + by apply HG.
    + by apply HS.
    + pose proof (nc_atoms k Hvk Hcck ltac:(by rewrite Hck)) as Ha. rewrite Hck in Ha. simpl in Ha.
      destruct (Ha a Hn) as [Hb|[Hs|Ho]].
      * by destruct (proj1 Hf a Hb H).
      * by apply HS.
      * eapply OutOcc_proper in Ho; [|exact HΩc]. destruct Ho as [Ho|[Ho|Ho]]; [|by apply HN|by apply HU].
        by eapply nc_m_atom.
    + by eapply nc_m_atom.
    + by apply HN.
    + by apply HU.
  - intros r Hst Hn.
    pose proof (nc_regions k Hvk Hcck ltac:(by rewrite Hck)) as Hr. rewrite Hck in Hr. simpl in Hr.
    destruct HΩc as (HAc & HNc & HUc).
    destruct (Hr r Hn) as [[Hb|[Hs|[Ho|[Ho|[Ho|Ho]]]]]|Hs]; [| | | | | |left; apply HS; by eapply nc_loc_in].
    + (* a binder of the clause: fresh for [C] and outside [A] *)
      left. destruct (proj2 Hf r Hb) as [HC HA].
      eapply nc_none_eq in HA; [|symmetry; exact HAc].
      destruct Hst as [H|[H|[H|[H|[H|H]]]]].
      * by apply HG.
      * by apply HS.
      * done.
      * destruct H as (R0 & s0 & Hs0' & [Heq|Ho]).
        -- injection Heq as ->. congruence.
        -- destruct s0 as [|f]; [done|]. by destruct Ho as (π & L & _ & ?).
      * by apply HN.
      * by apply HU.
    + left. by apply HS.
    + left. apply HN. by rewrite <-HNc.
    + left. apply HU. by rewrite <-HUc.
    + left. eapply nc_m_st; [exact Halloc|exact Hsort|]. by eapply nc_st_eq.
    + (* the shared output starts it *)
      destruct (ac_A Ω !! r) as [[|f]|] eqn:E.
      2:{ left. eapply nc_m_st; [exact Halloc|exact Hsort|]. by exists f. }
      all: right; (split_and!; [|eapply nc_st_eq; [apply HOc|exact Ho]|intros [g Hg]; congruence]).
      all: intros i q Hq; destruct (decide (NRegion r ∈ pat_names q)) as [?|Hni]; [done|exfalso].
      all: destruct (Hclause i q Hq) as (kq & Ωq & Oq & Hvq & Hccq & Hcq & HΩq & HOq).
      all: pose proof (nc_frame kq Hvq Hccq ltac:(by rewrite Hcq)) as Hfr; rewrite Hcq in Hfr; simpl in Hfr.
      all: assert (Hsq : nc_st (ac_A Ω) r) by (eapply nc_st_eq; [apply HΩq|apply Hfr; [exact Hni|]];
             eapply nc_st_eq; [symmetry; apply HOq|]; eapply nc_st_eq; [apply HOc|exact Ho]).
      all: destruct Hsq as [g Hg]; congruence.
Qed.
