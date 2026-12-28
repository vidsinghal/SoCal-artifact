(** * lem:subst-val and lem:rename-var on typing derivations

    One generalized induction on the inductive typing judgment
    ([typed_ts]) proves both. A node of the original derivation, at
    variable environment [Γₙ], is matched by a node of the target at
    [Γₙ'], related by four invariants ([TsInv]):
    - (A) every variable [e] names, typed in [Γₙ] and other than [x]
      while [x] is free, is typed alike in [Γₙ'] at its image: [y_f] for
      a variable of [v] bound by a renamed binder, itself otherwise;
    - (B) every entry of [Γₙ'] is located in the node's [Σ], so the
      target's variable environment names no atom or region that [Σ] does
      not;
    - (C) while [x] is free, [Γₙ(x)] is [x]'s type [τ̂₁];
    - (D) while [x] is free, [v] is available in [Γₙ'] at [τ̂₁]: [Γₙ'(y) =
      τ̂₁] for [v = y], [lty_loc τ̂₁ = l] for [v = l^ρ].

    The proof:
    - (A) and (C) carry T-Var;
    - (D) carries the substituted leaf, built at the node's own [Θ] and
      [Σ] from the premises of the T-Var instance it replaces;
    - (B) carries every freshness premise ([FreshCtx_tenv]): the target's
      variable environment may expose entries the original hides (the
      base [Γ]'s entry at [x], an outer entry under a renamed binder), but
      their locations are in [Σ], which grows inward, and a bound name is
      fresh for [Σ].

    Source statements, exactly:
    - [lem_subst_val]: [Γ[x ↦ τ̂₁]] types [e]; [Γ] types [v] at [τ̂₁] with
      the input as output; the locations of [Γ]'s range are in [Σ]. Then
      [Γ] types [tsubst x v e] at the same [Θ], contexts, located type and
      outputs.
    - [lem_rename_var]: [Γ[x ↦ τ̂₁]] types [e]; [x'] is not in [dom Γ] and
      occurs nowhere in [e]; the location of [τ̂₁] and of [Γ]'s range are
      in [Σ]. Then [Γ[x' ↦ τ̂₁]] types [var_rename x x' e]. The hypothesis
      [x' ∉ dom Γ] is not used, as the source proof observes.

    Nothing more is assumed: no [x ∉ dom Γ], variable uniqueness,
    clause-completeness or no-shadowing condition. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Syntax Results.Syntax Names Results.Names Envs Results.Envs Deriv
  Typing Results.Typing Coherent Results.Coherent Results.OutputAtoms Rename Results.Rename Subst CASubst Results.CASubst ValSubst Results.ValSubst.

Ltac conjs := repeat match goal with |- _ ∧ _ => split end.

(** ** Variable environments *)

Lemma lookup_bind_vars_notin Γ bs z : z ∉ bs.*1 → bind_vars Γ bs !! z = Γ !! z.
Proof.
  unfold bind_vars. revert Γ. induction bs as [|b bs IH]; intros Γ Hz; simpl; [done|].
  rewrite IH by set_solver. apply lookup_insert_ne. set_solver.
Qed.

(** Renaming a clause's binders by a map injective on them and the key. *)
Lemma lookup_bind_vars_map (f : Var → Var) Γ Γ' bs z :
  (∀ a b, a ∈ z :: bs.*1 → b ∈ z :: bs.*1 → f a = f b → a = b) → z ∈ bs.*1 →
  bind_vars Γ' ((λ b : Var * LTy, (f b.1, b.2)) <$> bs) !! f z = bind_vars Γ bs !! z.
Proof.
  unfold bind_vars. intros Hinj Hz. revert Γ Γ'. induction bs as [|b bs IH] using rev_ind; intros Γ Γ'.
  - by apply elem_of_nil in Hz.
  - rewrite fmap_app, !foldl_app. simpl. destruct (decide (z = b.1)) as [->|Hne].
    + by rewrite !lookup_insert.
    + rewrite !lookup_insert_ne; [|done|].
      * apply IH; [intros a c Ha Hc; apply Hinj; set_solver|]. rewrite fmap_app in Hz. simpl in Hz. set_solver.
      * intros Heq. apply Hne. apply Hinj; [set_solver|rewrite fmap_app; simpl; set_solver|done].
Qed.

Lemma lookup_bind_vars_map_notin (f : Var → Var) Γ' bs w :
  (∀ b, b ∈ bs.*1 → f b ≠ w) → bind_vars Γ' ((λ b : Var * LTy, (f b.1, b.2)) <$> bs) !! w = Γ' !! w.
Proof.
  intros H. apply lookup_bind_vars_notin. intros Hin. rewrite <-list_fmap_compose in Hin.
  apply elem_of_list_fmap in Hin as ([b t] & Hw & Hb). simpl in Hw. apply (H b); [|done].
  apply elem_of_list_fmap. by exists (b, t).
Qed.

Lemma bind_vars_entries Γ bs z t : bind_vars Γ bs !! z = Some t → Γ !! z = Some t ∨ ∃ b, b ∈ bs ∧ b.2 = t.
Proof.
  unfold bind_vars. revert Γ. induction bs as [|b bs IH]; intros Γ H; simpl in *; [by left|].
  destruct (IH _ H) as [Hl|(b' & Hb' & <-)]; [|right; exists b'; set_solver].
  destruct (decide (z = b.1)) as [->|Hne].
  - rewrite lookup_insert in Hl. injection Hl as <-. right. exists b. set_solver.
  - rewrite lookup_insert_ne in Hl by done. by left.
Qed.

(** A bound atom or region, fresh for [Σ], is fresh for any variable
    environment whose entries are located in [Σ]. *)
Lemma FreshCtx_tenv a Γ Γ' Σ C Ω :
  (∀ z, a ≠ NVar z) → (∀ z t, Γ' !! z = Some t → lty_loc t ∈ Σ) →
  FreshCtx a (MkTyCtx Γ Σ C) Ω → FreshCtx a (MkTyCtx Γ' Σ C) Ω.
Proof.
  intros Ha HΓ (H1 & H2 & H3 & H4 & H5 & H6). unfold FreshCtx, Fresh in *. simpl in *. conjs; try done.
  intros Hin. apply elem_of_tenv_names in Hin as (z & t & Hz & [->|Hn]); [by apply (Ha z)|].
  apply H2. apply elem_of_locset_names. exists (lty_loc t). split; [by apply (HΓ z)|done].
Qed.

(** ** The rules, at a changed variable environment *)

Section rules.
  Context (DD : Decls) (FD : list FunDecl).

  Lemma Rule_App_env ts xs ef Θ Γ Γ' Σ C Ω f locs args args' t Ω' :
    length args' = length args →
    Rule_App DD FD ts xs ef (MkEJ Θ (MkTyCtx Γ Σ C) Ω (EApp f locs args) t Ω') →
    Rule_App DD FD ts xs ef (MkEJ Θ (MkTyCtx Γ' Σ C) Ω (EApp f locs args') t Ω').
  Proof.
    intros Hl. destruct Ω as [A N U], Ω' as [A' N' U']. simpl.
    intros H. rewrite <-Hl in H. exact H.
  Qed.

  Lemma Rule_Data_env τs Ls Ls' Θ Γ Γ' Σ C Ω K l args args' t Ω' :
    length args' = length args →
    Rule_Data DD τs Ls Ls' (MkEJ Θ (MkTyCtx Γ Σ C) Ω (EData K l args) t Ω') →
    Rule_Data DD τs Ls Ls' (MkEJ Θ (MkTyCtx Γ' Σ C) Ω (EData K l args') t Ω').
  Proof. intros Hl. destruct Ω as [A N U], Ω' as [A' N' U']. simpl. intros H. rewrite <-Hl in H. exact H. Qed.

  Lemma Rule_Start_env Θ Γ Γ' Σ C Ω l R τ e e' t Ω' :
    (∀ z s, Γ' !! z = Some s → lty_loc s ∈ Σ) →
    Rule_Start DD (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELetLoc l (LStart R τ) e) t Ω') →
    Rule_Start DD (MkEJ Θ (MkTyCtx Γ' Σ C) Ω (ELetLoc l (LStart R τ) e') t Ω').
  Proof.
    intros HΓ. simpl. intros (H1 & H2 & H3 & H4 & H5 & H6). conjs; try done.
    eapply FreshCtx_tenv; [intros ? [=]|done|done].
  Qed.

  Lemma Rule_Tags_env τs L0 Θ Γ Γ' Σ C Ω l l' K e e' t Ω' :
    (∀ z s, Γ' !! z = Some s → lty_loc s ∈ Σ) →
    Rule_Tags DD τs L0 (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELetLoc l (LAdvTags l' K) e) t Ω') →
    Rule_Tags DD τs L0 (MkEJ Θ (MkTyCtx Γ' Σ C) Ω (ELetLoc l (LAdvTags l' K) e') t Ω').
  Proof.
    intros HΓ. destruct Ω as [A N U]. simpl. intros (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9). conjs; try done.
    eapply FreshCtx_tenv; [intros ? [=]|done|done].
  Qed.

  Lemma Rule_Field_env Θ Γ Γ' Σ C Ω l l' K jj t0 e e' t Ω' :
    (∀ z s, Γ' !! z = Some s → lty_loc s ∈ Σ) →
    Rule_Field DD (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELetLoc l (LAdvField l' K jj t0) e) t Ω') →
    Rule_Field DD (MkEJ Θ (MkTyCtx Γ' Σ C) Ω (ELetLoc l (LAdvField l' K jj t0) e') t Ω').
  Proof.
    intros HΓ. destruct Ω as [A N U]. simpl. intros (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11).
    conjs; try done. eapply FreshCtx_tenv; [intros ? [=]|done|done].
  Qed.

  Lemma Rule_After_env Θ Γ Γ' Σ C Ω l t' e e' t Ω' :
    (∀ z s, Γ' !! z = Some s → lty_loc s ∈ Σ) →
    Rule_After DD (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELetLoc l (LAfter t') e) t Ω') →
    Rule_After DD (MkEJ Θ (MkTyCtx Γ' Σ C) Ω (ELetLoc l (LAfter t') e') t Ω').
  Proof.
    intros HΓ. destruct Ω as [A N U]. simpl. intros (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11).
    conjs; try done. eapply FreshCtx_tenv; [intros ? [=]|done|done].
  Qed.

  Lemma Rule_LetRegion_env A2 U2 Θ Γ Γ' Σ C Ω R τa e e' t Ω' :
    (∀ z s, Γ' !! z = Some s → lty_loc s ∈ Σ) →
    Rule_LetRegion A2 U2 (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELetRegion R τa e) t Ω') →
    Rule_LetRegion A2 U2 (MkEJ Θ (MkTyCtx Γ' Σ C) Ω (ELetRegion R τa e') t Ω').
  Proof.
    intros HΓ. destruct Ω' as [A' N' U']. simpl. intros (H1 & H2 & H3 & H4 & H5 & H6 & H7). conjs; try done.
    eapply FreshCtx_tenv; [intros ? [=]|done|done].
  Qed.
End rules.

(** ** The generalized induction *)

Section gen.
  Context (DD : Decls) (FD : list FunDecl) (x : Var) (v : Val) (yf : Var) (t1 : LTy).
  Context (Hyf_x : yf ≠ x) (Hyf_v : is_y v yf = false).

  Definition ValAt (Γ' : TEnv) : Prop :=
    match v with VVar y => Γ' !! y = Some t1 | VLoc l => lty_loc t1 = l end.

  Definition idx (yb : bool) (z : Var) : Var := if yb && is_y v z then yf else z.

  Definition TsInv (act yb : bool) (ns : list Name) (Γn Γn' : TEnv) (Σ : LocSet) : Prop :=
    (∀ z t, NVar z ∈ ns → Γn !! z = Some t → ¬ (act = true ∧ z = x) → Γn' !! idx yb z = Some t) ∧
    (∀ z t, Γn' !! z = Some t → lty_loc t ∈ Σ) ∧
    (act = true → Γn !! x = Some t1) ∧
    (act = true → ValAt Γn') ∧
    NVar yf ∉ ns.

  Lemma TsInv_sub act yb ns ns' Γn Γn' Σ : TsInv act yb ns Γn Γn' Σ → (∀ n, n ∈ ns' → n ∈ ns) → TsInv act yb ns' Γn Γn' Σ.
  Proof. intros (HA & HB & HC & HD & HE) Hs. unfold TsInv. conjs; try done; [intros; apply HA; auto|]. intros H. by apply HE, Hs. Qed.

  (** A value leaf, at any environment satisfying the invariant. *)
  Lemma ts_val Θ Γn Γn' Σ C Ω w t Ω' act yb :
    TsInv act yb (val_names w) Γn Γn' Σ →
    Rule_Var DD (MkEJ Θ (MkTyCtx Γn Σ C) Ω (EVal w) t Ω') ∨ Rule_ConcLoc DD (MkEJ Θ (MkTyCtx Γn Σ C) Ω (EVal w) t Ω') →
    Typing DD FD (JExp (MkEJ Θ (MkTyCtx Γn' Σ C) Ω (EVal (tval x v yf act yb w)) t Ω')).
  Proof.
    intros (HA & HB & HC & HD & HE) [Hr|Hr].
    - destruct w as [z|l]; simpl in Hr; [|done]. destruct Hr as (Hz & HS & HT & HΩ). simpl.
      destruct (act && bool_decide (z = x)) eqn:Ex.
      + apply andb_true_iff in Ex as [-> Ez]. apply bool_decide_eq_true in Ez as ->.
        rewrite (HC eq_refl) in Hz. injection Hz as <-. specialize (HD eq_refl). unfold ValAt in HD.
        destruct v as [y|l].
        * apply T_Var. simpl. by conjs.
        * apply T_ConcLoc. simpl. conjs; [done|by rewrite <-HD|by rewrite <-HD|done].
      + assert (Hz' : Γn' !! (if yb && is_y v z then yf else z) = Some t).
        { unfold idx in HA. apply HA; [by left|done|]. intros [Ha Hzx]. rewrite Ha, bool_decide_eq_true_2 in Ex by done.
          discriminate. }
        apply T_Var. simpl. destruct (yb && is_y v z); simpl; by conjs.
    - destruct w as [z|l]; simpl in Hr; [done|]. apply T_ConcLoc. simpl. done.
  Qed.

  Lemma pat_con_ts act yb pats : pat_con <$> List.map (ts_pat x v yf act yb) pats = pat_con <$> pats.
  Proof. induction pats as [|[K bs e] pats IH]; [done|]. cbn [List.map]. by rewrite !fmap_cons, IH. Qed.

  Lemma Typing_val_inv Θ G Ω w t Ω' :
    Typing DD FD (JExp (MkEJ Θ G Ω (EVal w) t Ω')) →
    Rule_Var DD (MkEJ Θ G Ω (EVal w) t Ω') ∨ Rule_ConcLoc DD (MkEJ Θ G Ω (EVal w) t Ω').
  Proof. intros H. inversion H; subst; [by left|by right]. Qed.

  Local Notation P J := (match J with
    | JExp (MkEJ Θ (MkTyCtx Γn Σ C) Ω e t Ω') =>
        ∀ act yb Γn', TsInv act yb (expr_names e) Γn Γn' Σ →
          Typing DD FD (JExp (MkEJ Θ (MkTyCtx Γn' Σ C) Ω (ts x v yf act yb e) t Ω'))
    | JPat (MkPJ Θ s (MkTyCtx Γn Σ C) Ω p t Ω') =>
        ∀ act yb Γn', TsInv act yb (pat_names p) Γn Γn' Σ →
          Typing DD FD (JPat (MkPJ Θ s (MkTyCtx Γn' Σ C) Ω (ts_pat x v yf act yb p) t Ω'))
    | _ => True
    end).

  Theorem typed_ts J : Typing DD FD J → P J.
  Proof.
    induction 1 as [j Hr|j Hr|Θ G Ω f locs args t Ω' ts0 xs ef Hr Hargs IHargs
      |Θ G Ω K l args t Ω' τs Ls Ls' Hr Hf IHf Hs IHs
      |Θ Γ Σ C Ω z t0 e1 e2 t Ω1 Ω2 H1 IH1 H2 IH2
      |Θ s Γ Σ C Ω K bs e t Ω' Hr Hb IHb
      |Θ G Ω w pats t Ω' s Hr Hv IHv Hcl IHcl
      |Θ Γ Σ C A N U l R τ e t Ω' A1 N1 Hr HA HN Hb IHb
      |Θ Γ Σ C A N U l l' K e t Ω' τs L0 A1 N1 Hr HA HN Hb IHb
      |Θ Γ Σ C A N U l l' K jj t0 e t Ω' A1 Hr HA Hb IHb
      |Θ Γ Σ C A N U l t' e t Ω' A1 N1 Hr HA HN Hb IHb
      |Θ G A N U R τa e t A' N' U' A1 A2 U2 Hr HA Hb IHb
      |Θ fd Nb A0 N0 _ _ _ _ _|Θ P0 t Ω' R L τR A0 N0 _ _ _ _ _ _ _ _]; try done.
    - (* T-Var *)
      destruct j as [Θ [Γn Σ C] Ω e t Ω']. destruct e as [w| | | | | |]; try (by destruct Hr). intros act yb Γn' HI.
      apply (ts_val Θ Γn); [exact HI|by left].
    - (* T-Concrete-Loc *)
      destruct j as [Θ [Γn Σ C] Ω e t Ω']. destruct e as [w| | | | | |]; try (by destruct Hr). intros act yb Γn' HI.
      apply (ts_val Θ Γn); [exact HI|by right].
    - (* T-App *)
      destruct G as [Γn Σ C]. intros act yb Γn' HI. simpl. eapply T_App.
      + apply (Rule_App_env DD FD ts0 xs ef Θ Γn _ Σ C Ω f locs args); [by rewrite length_fmap|exact Hr].
      + intros i w a l' Hw Ha Hl. rewrite list_lookup_fmap in Hw. apply fmap_Some in Hw as (w0 & Hw & ->).
        specialize (IHargs i w0 a l' Hw Ha Hl). simpl in IHargs. apply (IHargs act yb Γn').
        eapply TsInv_sub; [done|]. intros n Hn. simpl. apply elem_of_list_further, elem_of_app. right.
        apply elem_of_list_join. exists (val_names w0). split; [done|].
        apply elem_of_list_fmap. exists w0. split; [done|]. by eapply elem_of_list_lookup_2.
    - (* T-DataConstructor *)
      destruct G as [Γn Σ C]. intros act yb Γn' HI. simpl. eapply T_Data.
      + apply (Rule_Data_env DD τs Ls Ls' Θ Γn _ Σ C Ω K l args); [by rewrite length_fmap|exact Hr].
      + intros jj w τj Hj1 Hj2 Hw Hτ. rewrite list_lookup_fmap in Hw. apply fmap_Some in Hw as (w0 & Hw & ->).
        specialize (IHf jj w0 τj Hj1 Hj2 Hw Hτ). simpl in IHf. apply (IHf act yb Γn').
        eapply TsInv_sub; [done|]. intros n Hn. simpl. do 2 apply elem_of_list_further.
        apply elem_of_list_join. exists (val_names w0). split; [done|].
        apply elem_of_list_fmap. exists w0. split; [done|]. by eapply elem_of_list_lookup_2.
      + intros tt w a Hw Ha. rewrite list_lookup_fmap in Hw. apply fmap_Some in Hw as (w0 & Hw & ->).
        specialize (IHs tt w0 a Hw Ha). simpl in IHs. apply (IHs act yb Γn').
        eapply TsInv_sub; [done|]. intros n Hn. simpl. do 2 apply elem_of_list_further.
        apply elem_of_list_join. exists (val_names w0). split; [done|].
        apply elem_of_list_fmap. exists w0. split; [done|]. by eapply elem_of_list_lookup_2.
    - (* T-Let *)
      intros act yb Γn' HI. simpl. eapply T_Let.
      + apply IH1. eapply TsInv_sub; [done|]. intros n Hn. simpl. set_solver.
      + apply IH2. destruct HI as (HA & HB & HC & HD & HE). unfold TsInv. conjs.
        * intros w s Hw Hs Hn. destruct (decide (w = z)) as [->|Hne].
          -- rewrite lookup_insert in Hs. injection Hs as <-. unfold idx, tb.
             destruct (is_y v z) eqn:Ey; rewrite ?orb_true_r, ?andb_true_r, ?orb_false_r; simpl;
               rewrite ?Ey, ?andb_true_r, ?andb_false_r; [apply lookup_insert|].
             destruct yb; simpl; apply lookup_insert.
          -- rewrite lookup_insert_ne in Hs by done.
             assert (Hidx : idx (yb || is_y v z) w = idx yb w).
             { unfold idx. destruct (is_y v w) eqn:Ew; rewrite ?andb_false_r, ?andb_true_r; [|done].
               destruct yb; [done|]. simpl. destruct (is_y v z) eqn:Ez; [|done]. exfalso. apply Hne.
               unfold is_y in Ew, Ez. destruct v; [|done]. apply bool_decide_eq_true in Ew, Ez. congruence. }
             rewrite Hidx. rewrite lookup_insert_ne.
             ++ apply HA; [simpl; set_solver|done|]. intros [-> ->]. apply Hn. split; [|done].
                simpl. rewrite bool_decide_eq_true_2; [done|congruence].
             ++ unfold idx, tb. intros Heq. destruct (yb && is_y v w) eqn:E1, (is_y v z) eqn:E2.
                ** apply Hne. unfold is_y in E1, E2. destruct v; [|done]. apply andb_true_iff in E1 as [_ E1].
                   apply bool_decide_eq_true in E1, E2. congruence.
                ** apply HE. first [rewrite Heq|rewrite <-Heq]; simpl; set_solver.
                ** apply HE. first [rewrite <-Heq|rewrite Heq]; simpl; set_solver.
                ** by apply Hne.
        * intros w s Hw. destruct (decide (w = tb v yf z)) as [->|Hne].
          -- rewrite lookup_insert in Hw. injection Hw as <-. set_solver.
          -- rewrite lookup_insert_ne in Hw by done. apply elem_of_union_l. by apply (HB w).
        * intros Hact. apply andb_true_iff in Hact as [Ha Hz]. apply bool_decide_eq_true in Hz.
          rewrite lookup_insert_ne by done. by apply HC.
        * intros Hact. apply andb_true_iff in Hact as [Ha Hz]. specialize (HD Ha). pose proof (tb_not_y v yf Hyf_v z) as Hn.
          unfold ValAt in *. destruct v as [y|l]; [|done]. rewrite lookup_insert_ne; [done|]. done.
        * intros Hin. apply HE. simpl. set_solver.
    - (* T-Pattern *)
      intros act yb Γn' HI. simpl. destruct HI as (HA & HB & HC & HD & HE).
      assert (Hyb : ∀ b, b ∈ bs.*1 → b ≠ yf).
      { intros b Hb0 ->. apply HE. simpl. apply elem_of_app. left. apply elem_of_list_join.
        apply elem_of_list_fmap in Hb0 as ([b' t'] & -> & Hb1). exists (NVar b' :: lty_names t'). split; [by left|].
        apply elem_of_list_fmap. by exists (b', t'). }
      apply T_Pattern.
      + destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6). simpl.
        assert (Hτ : (λ b : Var * LTy, lty_ty b.2) <$> ((λ b : Var * LTy, (tb v yf b.1, b.2)) <$> bs)
                     = (λ b : Var * LTy, lty_ty b.2) <$> bs) by (rewrite <-list_fmap_compose; by apply list_fmap_ext).
        rewrite Hτ. conjs.
        * done.
        * intros i b Hbi. rewrite list_lookup_fmap in Hbi. apply fmap_Some in Hbi as (b0 & Hbi & ->).
          eapply FreshCtx_tenv; [intros ? [=]|done|exact (H2 i b0 Hbi)].
        * by rewrite <-list_fmap_compose.
        * assert (Hf : fst <$> ((λ b : Var * LTy, (tb v yf b.1, b.2)) <$> bs) = tb v yf <$> (fst <$> bs))
            by (rewrite <-!list_fmap_compose; by apply list_fmap_ext).
          rewrite Hf. apply NoDup_fmap_2_strong; [|done].
          intros a b Ha0 Hb0. apply (tb_inj v yf); [by apply Hyb|by apply Hyb].
        * intros i b Hbi. rewrite list_lookup_fmap in Hbi. apply fmap_Some in Hbi as (b0 & Hbi & ->). exact (H5 i b0 Hbi).
        * intros i b Hbi. rewrite list_lookup_fmap in Hbi. apply fmap_Some in Hbi as (b0 & Hbi & ->). exact (H6 i b0 Hbi).
      + assert (Hbl : bind_locs Σ ((λ b : Var * LTy, (tb v yf b.1, b.2)) <$> bs) = bind_locs Σ bs)
          by (unfold bind_locs; by rewrite <-list_fmap_compose).
        rewrite Hbl. apply IHb. unfold TsInv. conjs.
        * intros w s0 Hw Hs Hn. destruct (decide (w ∈ bs.*1)) as [Hin|Hout].
          -- assert (Hi : idx (yb || existsb (is_y v) bs.*1) w = tb v yf w).
             { unfold idx, tb. destruct (is_y v w) eqn:Ew; [|by rewrite andb_false_r].
               assert (Hex : existsb (is_y v) bs.*1 = true)
                 by (apply existsb_exists; exists w; split; [by apply elem_of_list_In|done]).
               by rewrite Hex, orb_true_r. }
             rewrite Hi, (lookup_bind_vars_map (tb v yf) Γ Γn'); [done| |done].
             intros a b Ha0 Hb0. apply (tb_inj v yf).
             ++ apply elem_of_cons in Ha0 as [->|Ha0]; [|by apply Hyb]. intros ->. apply HE. simpl. set_solver.
             ++ apply elem_of_cons in Hb0 as [->|Hb0]; [|by apply Hyb]. intros ->. apply HE. simpl. set_solver.
          -- rewrite lookup_bind_vars_notin in Hs by done.
             assert (Hi : idx (yb || existsb (is_y v) bs.*1) w = idx yb w).
             { unfold idx. destruct (is_y v w) eqn:Ew; rewrite ?andb_false_r, ?andb_true_r; [|done].
               destruct yb; [done|]. simpl. destruct (existsb (is_y v) bs.*1) eqn:Eb; [|done]. exfalso.
               apply existsb_exists in Eb as (b & Hbm & Eb). apply elem_of_list_In in Hbm. apply Hout.
               unfold is_y in Ew, Eb. destruct v; [|done]. apply bool_decide_eq_true in Ew, Eb. by subst. }
             rewrite Hi, lookup_bind_vars_map_notin.
             ++ apply HA; [simpl; set_solver|done|]. intros [-> ->]. apply Hn. split; [|done].
                simpl. by rewrite bool_decide_eq_true_2.
             ++ intros b Hbm Heq. unfold idx, tb in Heq. destruct (is_y v b) eqn:Eb, (yb && is_y v w) eqn:Ew.
                ** apply Hout. unfold is_y in Eb, Ew. destruct v; [|done]. apply andb_true_iff in Ew as [_ Ew].
                   apply bool_decide_eq_true in Eb, Ew. by subst.
                ** apply HE. first [rewrite Heq|rewrite <-Heq]; simpl; set_solver.
                ** apply (Hyb b Hbm). congruence.
                ** apply Hout. by subst.
        * intros w s0 Hw. apply bind_vars_entries in Hw as [Hw|(b & Hbm & <-)].
          -- unfold bind_locs. apply elem_of_union_l. by apply (HB w).
          -- unfold bind_locs. apply elem_of_union_r. apply elem_of_list_to_set. apply elem_of_list_fmap in Hbm as (b0 & -> & Hb0).
             apply elem_of_list_fmap. by exists b0.
        * intros Hact. apply andb_true_iff in Hact as [Ha Hx]. apply bool_decide_eq_true in Hx.
          rewrite lookup_bind_vars_notin by done. by apply HC.
        * intros Hact. apply andb_true_iff in Hact as [Ha Hx]. specialize (HD Ha).
          assert (Hn : ∀ b, match v with VVar y => tb v yf b ≠ y | VLoc _ => True end) by (intros b; apply (tb_not_y v yf Hyf_v)).
          unfold ValAt in *. destruct v as [y|l]; [|done]. rewrite lookup_bind_vars_map_notin; [done|].
          intros b _. apply Hn.
        * intros Hin. apply HE. simpl. set_solver.
    - (* T-Case *)
      destruct G as [Γn Σ C]. intros act yb Γn' HI. simpl. eapply T_Case.
      + destruct Hr as [H1 H2]. split; [by rewrite pat_con_ts|]. intros K' τs' Hc. rewrite pat_con_ts. by apply (H2 K' τs').
      + apply IHv. eapply TsInv_sub; [done|]. intros n Hn. simpl. apply elem_of_app. left. done.
      + intros i p Hp. rewrite list_lookup_map_std in Hp. apply fmap_Some in Hp as (p0 & Hp & ->).
        specialize (IHcl i p0 Hp). simpl in IHcl. apply IHcl. eapply TsInv_sub; [done|]. intros n Hn. simpl.
        apply elem_of_app. right. apply elem_of_list_join. exists (pat_names p0). split; [done|].
        apply elem_of_list_In, in_map_iff. exists p0. split; [done|]. apply elem_of_list_In. by eapply elem_of_list_lookup_2.
    - (* T-LetLoc-Start *)
      intros act yb Γn' HI. simpl. eapply T_Start; [|exact HA|exact HN|].
      + eapply (Rule_Start_env DD Θ Γ); [exact (proj1 (proj2 HI))|exact Hr].
      + apply IHb. eapply TsInv_sub; [done|]. intros n Hn. simpl. set_solver.
    - (* T-LetLoc-Advance-Tags *)
      intros act yb Γn' HI. simpl. eapply T_Tags; [|exact HA|exact HN|].
      + eapply (Rule_Tags_env DD τs L0 Θ Γ); [exact (proj1 (proj2 HI))|exact Hr].
      + apply IHb. eapply TsInv_sub; [done|]. intros n Hn. simpl. set_solver.
    - (* T-LetLoc-Advance-Field *)
      intros act yb Γn' HI. simpl. eapply T_Field; [|exact HA|].
      + eapply (Rule_Field_env DD Θ Γ); [exact (proj1 (proj2 HI))|exact Hr].
      + apply IHb. eapply TsInv_sub; [done|]. intros n Hn. simpl. set_solver.
    - (* T-LetLoc-After *)
      intros act yb Γn' HI. simpl. eapply T_After; [|exact HA|exact HN|].
      + eapply (Rule_After_env DD Θ Γ); [exact (proj1 (proj2 HI))|exact Hr].
      + apply IHb. eapply TsInv_sub; [done|]. intros n Hn. simpl. set_solver.
    - (* T-LetRegion *)
      destruct G as [Γn Σ C]. intros act yb Γn' HI. simpl. eapply T_LetRegion; [|exact HA|].
      + eapply (Rule_LetRegion_env A2 U2 Θ Γn); [exact (proj1 (proj2 HI))|exact Hr].
      + apply IHb. eapply TsInv_sub; [done|]. intros n Hn. simpl. set_solver.
  Qed.
End gen.

(** ** The two source statements *)

Section source.
  Context (DD : Decls) (FD : list FunDecl).

  Lemma tsub_fresh_spec x v e :
    NVar (tsub_fresh x v e) ∉ NVar x :: val_names v ++ expr_names e.
  Proof. apply fresh_var_exists. Qed.

  Lemma tsub_fresh_x x v e : tsub_fresh x v e ≠ x.
  Proof. intros H. apply (tsub_fresh_spec x v e). rewrite H. by left. Qed.

  Lemma tsub_fresh_v x v e : is_y v (tsub_fresh x v e) = false.
  Proof.
    unfold is_y. destruct v as [y|l]; [|done]. apply bool_decide_eq_false. intros H. apply (tsub_fresh_spec x (VVar y) e).
    rewrite H. right. by left.
  Qed.

  Lemma tsub_fresh_e x v e : NVar (tsub_fresh x v e) ∉ expr_names e.
  Proof. intros H. apply (tsub_fresh_spec x v e). right. apply elem_of_app. by right. Qed.

  Lemma Typing_val_inv' Θ G Ω w t Ω' :
    Typing DD FD (JExp (MkEJ Θ G Ω (EVal w) t Ω')) →
    Rule_Var DD (MkEJ Θ G Ω (EVal w) t Ω') ∨ Rule_ConcLoc DD (MkEJ Θ G Ω (EVal w) t Ω').
  Proof. intros H. inversion H; subst; [by left|by right]. Qed.

  (** lem:subst-val. *)
  Theorem lem_subst_val Θ Γ Σ C Ω x t1 e t Ω' v :
    Typing DD FD (JExp (MkEJ Θ (MkTyCtx (<[x := t1]> Γ) Σ C) Ω e t Ω')) →
    Typing DD FD (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (EVal v) t1 Ω)) →
    (∀ y s, Γ !! y = Some s → lty_loc s ∈ Σ) →
    Typing DD FD (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (tsubst x v e) t Ω')).
  Proof.
    intros He Hv HΓ. set (yf := tsub_fresh x v e).
    apply (typed_ts DD FD x v yf t1 (tsub_fresh_x x v e) (tsub_fresh_v x v e) _ He true false Γ).
    unfold TsInv. split_and!.
    - intros z s Hz Hs Hn. unfold idx. simpl. rewrite lookup_insert_ne in Hs; [done|]. intros ->. by apply Hn.
    - done.
    - intros _. apply lookup_insert.
    - intros _. destruct (Typing_val_inv' _ _ _ _ _ _ Hv) as [Hr|Hr]; destruct v as [y|l]; simpl in Hr; try done.
      + by destruct Hr as (Hy & _).
      + by destruct Hr as (Hl & _).
    - apply tsub_fresh_e.
  Qed.

  (** The same at any admissible fresh variable [y_f], not only the
      canonical one. *)
  Theorem lem_subst_val_any Θ Γ Σ C Ω x t1 e t Ω' v yf :
    yf ≠ x → is_y v yf = false → NVar yf ∉ expr_names e →
    Typing DD FD (JExp (MkEJ Θ (MkTyCtx (<[x := t1]> Γ) Σ C) Ω e t Ω')) →
    Typing DD FD (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (EVal v) t1 Ω)) →
    (∀ y s, Γ !! y = Some s → lty_loc s ∈ Σ) →
    Typing DD FD (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ts x v yf true false e) t Ω')).
  Proof.
    intros H1 H2 H3 He Hv HΓ. apply (typed_ts DD FD x v yf t1 H1 H2 _ He true false Γ).
    unfold TsInv. split_and!.
    - intros z s Hz Hs Hn. unfold idx. simpl. rewrite lookup_insert_ne in Hs; [done|]. intros ->. by apply Hn.
    - done.
    - intros _. apply lookup_insert.
    - intros _. destruct (Typing_val_inv' _ _ _ _ _ _ Hv) as [Hr|Hr]; destruct v as [y|l]; simpl in Hr; try done.
      + by destruct Hr as (Hy & _).
      + by destruct Hr as (Hl & _).
    - done.
  Qed.

  (** The representative at [v = x'], [x'] occurring nowhere in [e]: the
      lexical renaming of [x]'s free occurrences. *)
  Lemma ren_loc_vars x x' l : ren_loc [(NVar x, NVar x')] l = l.
  Proof. by destruct l as [a [R π]]. Qed.

  Lemma ren_lty_vars x x' t : ren_lty [(NVar x, NVar x')] t = t.
  Proof. destruct t as [τ l]. unfold ren_lty. simpl. by rewrite ren_loc_vars. Qed.

  Lemma ren_le_vars x x' le : ren_le [(NVar x, NVar x')] le = le.
  Proof. destruct le; simpl; by rewrite ?ren_loc_vars, ?ren_lty_vars. Qed.

  Lemma ren_nil_loc l : ren_loc [] l = l.
  Proof. by destruct l as [a [R π]]. Qed.

  Lemma ts_var_rename x x' yf :
    (∀ e act, NVar x' ∉ expr_names e →
       ts x (VVar x') yf act false e = rn (if act then [(NVar x, NVar x')] else []) e) ∧
    (∀ p act, NVar x' ∉ pat_names p →
       ts_pat x (VVar x') yf act false p = rn_pat (if act then [(NVar x, NVar x')] else []) p).
  Proof.
    assert (Hv : ∀ act w, NVar x' ∉ val_names w →
              tval x (VVar x') yf act false w = ren_val (if act then [(NVar x, NVar x')] else []) w).
    { intros act [z|l] Hn; simpl.
      - destruct act; simpl.
        + unfold ren_var. simpl. destruct (decide (NVar x = NVar z)) as [[= ->]|Hne]; simpl.
          * by rewrite bool_decide_eq_true_2.
          * rewrite bool_decide_eq_false_2; [done|]. intros ->. by apply Hne.
        + done.
      - destruct act; [by rewrite ren_loc_vars|by rewrite ren_nil_loc]. }
    assert (His : ∀ z, NVar z ≠ NVar x' → is_y (VVar x') z = false).
    { intros z Hz. unfold is_y. apply bool_decide_eq_false. congruence. }
    apply (Expr_mutind
      (λ e, ∀ act, NVar x' ∉ expr_names e → ts x (VVar x') yf act false e = rn (if act then [(NVar x, NVar x')] else []) e)
      (λ p, ∀ act, NVar x' ∉ pat_names p →
         ts_pat x (VVar x') yf act false p = rn_pat (if act then [(NVar x, NVar x')] else []) p)); simpl.
    - intros w act Hn. by rewrite Hv.
    - intros f locs args act Hn. f_equal.
      + destruct act; [rewrite (list_fmap_ext _ id), list_fmap_id; [done|]; intros; by rewrite ren_loc_vars|].
        rewrite (list_fmap_ext _ id), list_fmap_id; [done|]. intros. by rewrite ren_nil_loc.
      + apply list_fmap_ext. intros i w Hw. apply Hv. intros Hin. apply Hn. apply elem_of_list_further, elem_of_app.
        right. apply elem_of_list_join. exists (val_names w). split; [done|]. apply elem_of_list_fmap. exists w.
        split; [done|]. by eapply elem_of_list_lookup_2.
    - intros K l args act Hn. f_equal.
      + destruct act; [by rewrite ren_loc_vars|by rewrite ren_nil_loc].
      + apply list_fmap_ext. intros i w Hw. apply Hv. intros Hin. apply Hn.
        do 2 apply elem_of_list_further. apply elem_of_list_join. exists (val_names w). split; [done|].
        apply elem_of_list_fmap. exists w. split; [done|]. by eapply elem_of_list_lookup_2.
    - intros z t e1 e2 IH1 IH2 act Hn.
      assert (Hz : NVar z ≠ NVar x') by (intros Heq; apply Hn; rewrite <-Heq; by left).
      unfold tb. rewrite His by done. simpl. f_equal.
      + destruct act; [by rewrite ren_lty_vars|by destruct t as [τ [a [R π]]]].
      + apply IH1. intros Hin. apply Hn. set_solver.
      + rewrite (bool_decide_eq_false_2 (z = x')) by congruence.
        rewrite IH2 by (intros Hin; apply Hn; set_solver). f_equal. destruct act; simpl; [|done].
        unfold shadow. simpl. destruct (decide (z = x)) as [->|Hne].
        * rewrite bool_decide_eq_false_2 by tauto. rewrite filter_cons_False; [done|]. set_solver.
        * rewrite bool_decide_eq_true_2 by done. rewrite filter_cons_True; [done|]. set_solver.
    - intros l le e IH act Hn. f_equal.
      + destruct l as [a [R π]]. by destruct act.
      + destruct act; [by rewrite ren_le_vars|by destruct le as [|[a [R π]]|[τ [a [R π]]]|[a [R π]] K j [τ [b [R' π']]]]].
      + rewrite IH by (intros Hin; apply Hn; set_solver). f_equal. destruct act; [|done].
        unfold shadow. rewrite filter_cons_True; [done|]. set_solver.
    - intros R τ e IH act Hn. f_equal. rewrite IH by (intros Hin; apply Hn; set_solver). f_equal. destruct act; [|done].
      unfold shadow. rewrite filter_cons_True; [done|]. set_solver.
    - intros w pats IH act Hn. f_equal.
      + apply Hv. intros Hin. apply Hn. set_solver.
      + induction IH as [|p ps Hp _ IHps]; simpl; [done|]. f_equal.
        * apply Hp. intros Hin. apply Hn. simpl. set_solver.
        * apply IHps. intros Hin. apply Hn. simpl in *. set_solver.
    - intros K bs e IH act Hn. f_equal.
      + apply list_fmap_ext. intros i [z [τ [a [R π]]]] Hb. unfold tb. simpl.
        rewrite (bool_decide_eq_false_2 (z = x')); [destruct act; done|]. intros Heq. apply Hn. apply elem_of_app. left.
        apply elem_of_list_join.
        exists (NVar z :: lty_names (MkLTy τ (MkLoc a (MkPos R π)))). split; [subst; by left|].
        apply elem_of_list_fmap. exists (z, MkLTy τ (MkLoc a (MkPos R π))). split; [done|]. by eapply elem_of_list_lookup_2.
      + assert (Hex : existsb (is_y (VVar x')) bs.*1 = false).
        { apply not_true_iff_false. intros (z & Hz & Ez)%existsb_exists. apply elem_of_list_In in Hz.
          rewrite His in Ez; [done|]. intros Heq. apply Hn. apply elem_of_app. left. apply elem_of_list_join.
          apply elem_of_list_fmap in Hz as ([z' t'] & -> & Hz). simpl in Heq. exists (NVar z' :: lty_names t').
          split; [rewrite <-Heq; by left|].
          apply elem_of_list_fmap. by exists (z', t'). }
        rewrite Hex. simpl. rewrite IH by (intros Hin; apply Hn; set_solver). f_equal. destruct act; simpl; [|done].
        unfold shadow. simpl. destruct (decide (x ∈ bs.*1)) as [Hin|Hout].
        * rewrite bool_decide_eq_false_2 by tauto. rewrite filter_cons_False; [done|].
          intros Hn'. apply Hn'. unfold binder_names. apply elem_of_list_join.
          apply elem_of_list_fmap in Hin as ([z t'] & -> & Hz). exists [NVar z; NAtom (loc_atom (lty_loc t'))].
          split; [by left|]. apply elem_of_list_fmap. by exists (z, t').
        * rewrite bool_decide_eq_true_2 by done. rewrite filter_cons_True; [done|].
          intros Hin. apply Hout. unfold binder_names in Hin. apply elem_of_list_join in Hin as (ns & Hns & Hb).
          apply elem_of_list_fmap in Hb as ([z t'] & -> & Hz). apply elem_of_cons in Hns as [[= ->]|Hns].
          -- apply elem_of_list_fmap. by exists (z, t').
          -- apply elem_of_list_singleton in Hns. discriminate.
  Qed.

  (** lem:rename-var. *)
  Theorem lem_rename_var Θ Γ Σ C Ω x x' t1 e t Ω' :
    Typing DD FD (JExp (MkEJ Θ (MkTyCtx (<[x := t1]> Γ) Σ C) Ω e t Ω')) →
    Γ !! x' = None → NVar x' ∉ expr_names e →
    lty_loc t1 ∈ Σ → (∀ y s, Γ !! y = Some s → lty_loc s ∈ Σ) →
    Typing DD FD (JExp (MkEJ Θ (MkTyCtx (<[x' := t1]> Γ) Σ C) Ω (var_rename x x' e) t Ω')).
  Proof.
    intros He _ Hx' Ht1 HΓ. set (yf := tsub_fresh x (VVar x') e).
    assert (Heq : var_rename x x' e = ts x (VVar x') yf true false e)
      by (unfold var_rename; symmetry; exact (proj1 (ts_var_rename x x' yf) e true Hx')).
    rewrite Heq.
    apply (typed_ts DD FD x (VVar x') yf t1 (tsub_fresh_x x _ e) (tsub_fresh_v x _ e) _ He true false (<[x' := t1]> Γ)).
    unfold TsInv. split_and!.
    - intros z s Hz Hs Hn. unfold idx. simpl. rewrite lookup_insert_ne in Hs; [|intros ->; by apply Hn].
      rewrite lookup_insert_ne; [done|]. intros ->. by apply Hx'.
    - intros z s Hz. destruct (decide (z = x')) as [->|Hne].
      + rewrite lookup_insert in Hz. by injection Hz as <-.
      + rewrite lookup_insert_ne in Hz by done. by apply (HΓ z).
    - intros _. apply lookup_insert.
    - intros _. simpl. apply lookup_insert.
    - apply tsub_fresh_e.
  Qed.
End source.

(** ** Capture freedom from typing *)

Section capture.
  Context (DD : Decls) (FD : list FunDecl).

  Lemma locset_names_mono X Y n : X ⊆ Y → n ∈ locset_names X → n ∈ locset_names Y.
  Proof. intros Hs (l & Hl & Hn)%elem_of_locset_names. apply elem_of_locset_names. exists l. split; [set_solver|done]. Qed.

  Lemma fresh_locset_names a G Ω : FreshCtx a G Ω → a ∉ locset_names (tc_S G).
  Proof. by intros (_ & H & _). Qed.

  Local Notation Q J := (match J with
    | JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω e t Ω') => ∀ n, n ∈ expr_binders e → (∀ z, n ≠ NVar z) → n ∉ locset_names Σ
    | JPat (MkPJ Θ s (MkTyCtx Γ Σ C) Ω p t Ω') => ∀ n, n ∈ pat_binders_names p → (∀ z, n ≠ NVar z) → n ∉ locset_names Σ
    | _ => True
    end).

  (** Every atom and region binder of a typed term is fresh for its
      complete-location set: no location of [Σ] names it. *)
  Theorem typed_binders_fresh J : Typing DD FD J → Q J.
  Proof.
    induction 1 as [j Hr|j Hr|Θ G Ω f locs args t Ω' ts0 xs ef Hr Hargs IHargs
      |Θ G Ω K l args t Ω' τs Ls Ls' Hr Hf IHf Hs IHs
      |Θ Γ Σ C Ω z t0 e1 e2 t Ω1 Ω2 H1 IH1 H2 IH2
      |Θ s Γ Σ C Ω K bs e t Ω' Hr Hb IHb
      |Θ G Ω w pats t Ω' s Hr Hv IHv Hcl IHcl
      |Θ Γ Σ C A N U l R τ e t Ω' A1 N1 Hr HA HN Hb IHb
      |Θ Γ Σ C A N U l l' K e t Ω' τs L0 A1 N1 Hr HA HN Hb IHb
      |Θ Γ Σ C A N U l l' K jj t0 e t Ω' A1 Hr HA Hb IHb
      |Θ Γ Σ C A N U l t' e t Ω' A1 N1 Hr HA HN Hb IHb
      |Θ G A N U R τa e t A' N' U' A1 A2 U2 Hr HA Hb IHb
      |Θ fd Nb A0 N0 _ _ _ _ _|Θ P0 t Ω' R L τR A0 N0 _ _ _ _ _ _ _ _]; try done.
    - destruct j as [Θ [Γ Σ C] Ω e t Ω']. destruct e as [w| | | | | |]; try (by destruct Hr).
      intros n Hn. by apply elem_of_nil in Hn.
    - destruct j as [Θ [Γ Σ C] Ω e t Ω']. destruct e as [w| | | | | |]; try (by destruct Hr).
      intros n Hn. by apply elem_of_nil in Hn.
    - destruct G. intros n Hn. by apply elem_of_nil in Hn.
    - destruct G. intros n Hn. by apply elem_of_nil in Hn.
    - intros n Hn Hnv. simpl in Hn. apply elem_of_cons in Hn as [->|Hn]; [by destruct (Hnv z)|].
      apply elem_of_app in Hn as [Hn|Hn]; [by apply IH1|]. intros Hin. apply (IH2 n Hn Hnv).
      eapply locset_names_mono; [|done]. set_solver.
    - intros n Hn Hnv. simpl in Hn. apply elem_of_app in Hn as [Hn|Hn].
      + apply elem_of_list_join in Hn as (ns & Hns & Hbn). apply elem_of_list_fmap in Hbn as ([y ty] & -> & Hbn).
        apply elem_of_cons in Hns as [->|Hns]; [by destruct (Hnv y)|]. apply elem_of_list_singleton in Hns as ->.
        destruct Hr as (_ & HF & _). apply elem_of_list_lookup_1 in Hbn as [i Hi].
        exact (fresh_locset_names _ _ _ (HF i _ Hi)).
      + intros Hin. apply (IHb n Hn Hnv). eapply locset_names_mono; [|done]. unfold bind_locs. set_solver.
    - destruct G as [Γ Σ C]. intros n Hn Hnv. simpl in Hn. apply elem_of_list_join in Hn as (ns & Hns & Hp).
      apply elem_of_list_In, in_map_iff in Hp as (p & <- & Hp). apply elem_of_list_In, elem_of_list_lookup_1 in Hp as [i Hi].
      exact (IHcl i p Hi n Hns Hnv).
    - intros n Hn Hnv. simpl in Hn. apply elem_of_cons in Hn as [->|Hn]; [|by apply IHb].
      destruct Hr as (_ & _ & _ & HF & _). exact (fresh_locset_names _ _ _ HF).
    - intros n Hn Hnv. simpl in Hn. apply elem_of_cons in Hn as [->|Hn]; [|by apply IHb].
      destruct Hr as (_ & _ & _ & _ & _ & _ & HF & _). exact (fresh_locset_names _ _ _ HF).
    - intros n Hn Hnv. simpl in Hn. apply elem_of_cons in Hn as [->|Hn]; [|by apply IHb].
      destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & HF & _). exact (fresh_locset_names _ _ _ HF).
    - intros n Hn Hnv. simpl in Hn. apply elem_of_cons in Hn as [->|Hn]; [|by apply IHb].
      destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & HF & _). exact (fresh_locset_names _ _ _ HF).
    - destruct G as [Γ Σ C]. intros n Hn Hnv. simpl in Hn. apply elem_of_cons in Hn as [->|Hn]; [|by apply IHb].
      destruct Hr as (_ & HF & _). exact (fresh_locset_names _ _ _ HF).
  Qed.

  (** Under lem:subst-val's hypotheses, no atom or region binder of [e]
      captures [v]: [tsubst x v e] is a capture-avoiding substitution, with
      no hypothesis beyond the source's. *)
  Theorem typed_ArFree Θ Γ Σ C Ω x t1 e t Ω' v :
    Typing DD FD (JExp (MkEJ Θ (MkTyCtx (<[x := t1]> Γ) Σ C) Ω e t Ω')) →
    Typing DD FD (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (EVal v) t1 Ω)) → ArFree v e.
  Proof.
    intros He Hv n Hn Hnv. destruct v as [y|l].
    - apply elem_of_list_singleton in Hnv as ->. by exists y.
    - exfalso. assert (Hl : l ∈ Σ).
      { inversion Hv; subst; simpl in *; [done|]. by destruct H0 as (_ & Hl & _). }
      apply (typed_binders_fresh _ He n Hn).
      + intros z ->. unfold val_names, loc_names, pos_names in Hnv. set_solver.
      + apply elem_of_locset_names. by exists l.
  Qed.

  Corollary typed_tsubst_CaSubst Θ Γ Σ C Ω x t1 e t Ω' v :
    Typing DD FD (JExp (MkEJ Θ (MkTyCtx (<[x := t1]> Γ) Σ C) Ω e t Ω')) →
    Typing DD FD (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (EVal v) t1 Ω)) → CaSubst {[x := v]} e (tsubst x v e).
  Proof. intros He Hv. apply tsubst_CaSubst. by eapply typed_ArFree. Qed.

  Lemma Typing_let_inv Θ Γ Σ C Ω x t1 e1 e2 t Ω2 :
    Typing DD FD (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 e1 e2) t Ω2)) →
    ∃ Ω1, Typing DD FD (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω e1 t1 Ω1)) ∧
          Typing DD FD (JExp (MkEJ Θ (MkTyCtx (<[x := t1]> Γ) (Σ ∪ {[lty_loc t1]}) C) Ω1 e2 t Ω2)).
  Proof. intros H. inversion H; subst; try (simpl in *; contradiction). eexists. split; eassumption. Qed.

  (** ** D-Let-Val's typed instance

      From a derivation of [let x : τ̂₁ = v in e₂], the typed representative
      of the reduct is derivable at the redex's own interface. The
      hypothesis on [Γ]'s range holds at runtime, where [Γ = ∅]. *)
  Theorem dletval_typed Θ Γ Σ C Ω x t1 v e t Ω2 :
    Typing DD FD (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 (EVal v) e) t Ω2)) →
    (∀ y s, Γ !! y = Some s → lty_loc s ∈ Σ) →
    Typing DD FD (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (tsubst x v e) t Ω2)).
  Proof.
    intros H HΓ. destruct (Typing_let_inv _ _ _ _ _ _ _ _ _ _ _ H) as (Ω1 & H1 & H2).
    destruct (Typing_val_inv' DD FD _ _ _ _ _ _ H1) as [Hr|Hr]; destruct v as [y|l]; simpl in Hr; try done.
    - destruct Hr as (Hy & HS & HT & HΩ).
      assert (HΣ : Σ ∪ {[lty_loc t1]} = Σ) by (apply leibniz_equiv; set_solver).
      rewrite HΣ in H2. assert (Hv : Typing DD FD (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω1 (EVal (VVar y)) t1 Ω1))).
      { apply T_Var. simpl. split_and!; try done; reflexivity. }
      pose proof (lem_subst_val DD FD Θ Γ Σ C Ω1 x t1 e t Ω2 (VVar y) H2 Hv HΓ) as Hs.
      eapply Typing_proper; [exact Hs|]. simpl. split_and!; try done; by symmetry.
    - destruct Hr as (Hl & HS & HT & HΩ).
      assert (HΣ : Σ ∪ {[lty_loc t1]} = Σ) by (apply leibniz_equiv; rewrite Hl; set_solver).
      rewrite HΣ in H2. assert (Hv : Typing DD FD (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω1 (EVal (VLoc l)) t1 Ω1))).
      { apply T_ConcLoc. simpl. split_and!; try done; reflexivity. }
      pose proof (lem_subst_val DD FD Θ Γ Σ C Ω1 x t1 e t Ω2 (VLoc l) H2 Hv HΓ) as Hs.
      eapply Typing_proper; [exact Hs|]. simpl. split_and!; try done; by symmetry.
  Qed.
End capture.
