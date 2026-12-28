(** * The typed bridges of D-Let-Val and D-Case

    def:step-renaming gives both rules the identity renaming. A reduct
    package therefore asks that the exact operational reduct be typed at
    the redex's own located type and outputs. The theorems here prove it
    for the reduct [osub] computes ([SoCal.OpSubst]), not for an
    α-variant.

    - [dletval_bridge] (D-Let-Val). From a derivation of
      [let x : τ̂₁ = v in e₂] and [Γ]'s range located in [Σ], the reduct
      is typed at the same [Θ], contexts, input, located type and outputs.
      - Typing makes [v] capture no atom or region ([typed_ArFree]), so
        [osub] takes its first branch. There it is [ts] at a fresh
        variable ([osub_singleton]), and [lem_subst_val_any] applies at
        any admissible fresh choice.
      - [Γ] may already bind [x] (overriding), and [e₂] may rebind [x] or
        [v]'s variable (shadowing, renaming); lem:subst-val covers both.
    - [dcase_bridge] (D-Case). The source proof, step by step.
      - Inversion: T-Case, T-Concrete-Loc at the scrutinee, and T-Pattern
        at the clause D-Case selects ([tinv_case], [tinv_concloc],
        [tinv_pattern]). The clause's subtree is clause-complete because
        the redex's is.
      - The atom stage: the clause's annotation atoms [L'_h ↦ L_{f,h}],
        all at once. The renaming is applied through one bijection, the
        product of the disjoint swaps [(L'_h L_{f,h})] ([fwd]), at
        lem:rename-atom's tree level ([TValid_am]). It agrees with
        D-Case's [rn (case_ren bs Lfs)] on the clause body, since no
        binder of the body binds an [L'_h] ([rn_atoms_textual]).
      - The value stage: lem:subst-val once per binder, at
        [VLoc (L_{f,h}^{ρ_h})]. Each value is typed by T-Concrete-Loc
        against [Σ'' = Σ ∪ {L_{f,h}^{ρ_h}}], at the field's type
        ([binder_coherent]). The iterated singletons are D-Case's
        simultaneous [θ] ([vsub_union_loc]), which is [osub]'s first
        branch ([vrep_nil]).
      - The interface: the bijection fixes [Γ], [Σ], [C] and the input,
        because no [L'_h] occurs there (T-Pattern's freshness) and no
        [L_{f,h}] does ([Grounded] and D-Case's freshness). It
        fixes the result type and the outputs, because no [L_{f,h}]
        occurs there ([lem_output_atoms], [result_atoms]) and no [L'_h]
        does. The latter is [CaseAtomsFixed], the one hypothesis not
        derived here. The source derives it from the nursery and
        result-location lemmas, which read store well-formedness.

      The bijection is local to the proof: the step's renaming is the
      identity, and the reduct is typed at the redex's own [t] and [Ω'].

    Every hypothesis is stated. None is a premise of the dynamic rule; the
    runtime invariant supplies them:
    - [WfDecl];
    - a clause-complete derivation;
    - environment-name containment ([Grounded], def:grounded);
    - [Γ]'s range in [Σ];
    - [CaseAtomsFixed].

    No reduct package and no preservation is assumed. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Chains Typing Results.Typing Rename
  Results.Rename Subst Results.Subst CASubst Results.CASubst ValSubst Results.ValSubst OpSubst Results.OpSubst
  Prepare Results.Prepare Admission Coherent Results.Coherent Dynamic Results.Dynamic AtomMap Results.AtomMap
  Results.AllocDomain Results.OutputAtoms Results.AtomEquiv Results.RenameAtom Results.Inversion Results.SubstVal.

(** ** D-Let-Val *)

Section letval.
  Context (DD : Decls) (FD : list FunDecl).

  Theorem dletval_bridge Θ S M E Γ Σ C Ω x t1 v e t Ω2 Θ' S' M' r' :
    BasicStep DD FD Θ S M E (ELet x t1 (EVal v) e) Θ' S' M' r' →
    Typing DD FD (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 (EVal v) e) t Ω2)) →
    (∀ y s, Γ !! y = Some s → lty_loc s ∈ Σ) →
    Θ' = Θ ∧ S' = S ∧ M' = M ∧ Typing DD FD (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω r' t Ω2)).
  Proof.
    intros Hs H HΓ. apply inv_letval in Hs as (-> & -> & -> & ->). split_and!; [done|done|done|].
    destruct (Typing_let_inv DD FD _ _ _ _ _ _ _ _ _ _ _ H) as (Ω1 & H1 & H2).
    assert (Hpart : Σ ∪ {[lty_loc t1]} = Σ ∧ Typing DD FD (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω1 (EVal v) t1 Ω1)) ∧
                    AlCtxEq Ω1 Ω).
    { destruct (Typing_val_inv' DD FD _ _ _ _ _ _ H1) as [Hr|Hr]; destruct v as [y|l]; simpl in Hr; try done.
      - destruct Hr as (Hy & HS & HT & HΩ). split_and!; [apply leibniz_equiv; set_solver| |done].
        apply T_Var. simpl. split_and!; try done; reflexivity.
      - destruct Hr as (Hl & HS & HT & HΩ). split_and!; [apply leibniz_equiv; rewrite Hl; set_solver| |done].
        apply T_ConcLoc. simpl. split_and!; try done; reflexivity. }
    destruct Hpart as (HΣ & Hv & HΩ). rewrite HΣ in H2.
    destruct (osub_singleton (footprint FD Θ S M E (ELet x t1 (EVal v) e)) x v e (typed_ArFree DD FD _ _ _ _ _ _ _ _ _ _ _ H2 Hv))
      as (yf & Hx & Hy & Hn & ->).
    pose proof (lem_subst_val_any DD FD Θ Γ Σ C Ω1 x t1 e t Ω2 v yf Hx Hy Hn H2 Hv HΓ) as Hres.
    eapply Typing_proper; [exact Hres|]. simpl. split_and!; try done; by symmetry.
  Qed.
End letval.

(** ** A product of disjoint swaps *)

Fixpoint fwd (ps : list (Atom * Atom)) (a : Atom) : Atom :=
  match ps with [] => a | p :: ps' => swp p.1 p.2 (fwd ps' a) end.
Fixpoint bwd (ps : list (Atom * Atom)) (a : Atom) : Atom :=
  match ps with [] => a | p :: ps' => bwd ps' (swp p.1 p.2 a) end.

Lemma fwd_bwd ps a : fwd ps (bwd ps a) = a.
Proof. revert a. induction ps as [|p ps IH]; intros a; simpl; [done|]. rewrite IH. apply swp_invol. Qed.

Lemma bwd_fwd ps a : bwd ps (fwd ps a) = a.
Proof. revert a. induction ps as [|p ps IH]; intros a; simpl; [done|]. rewrite swp_invol. apply IH. Qed.

Global Instance fwd_cancel ps : Cancel (=) (fwd ps) (bwd ps).
Proof. intros a. apply fwd_bwd. Qed.
Global Instance fwd_inj ps : Inj (=) (=) (fwd ps).
Proof. intros a b H. rewrite <-(bwd_fwd ps a), <-(bwd_fwd ps b). by rewrite H. Qed.

Lemma fwd_off Ls Lfs a : length Ls = length Lfs → a ∉ Ls → a ∉ Lfs → fwd (zip Ls Lfs) a = a.
Proof.
  revert Lfs. induction Ls as [|L Ls' IH]; intros [|Lf Lfs'] Hl Ha Haf; simpl in *; try done.
  rewrite IH by (lia || set_solver). unfold swp. rewrite !decide_False by set_solver. done.
Qed.

Lemma fwd_on Ls Lfs i L Lf :
  NoDup Ls → NoDup Lfs → length Ls = length Lfs → (∀ a, a ∈ Lfs → a ∉ Ls) →
  Ls !! i = Some L → Lfs !! i = Some Lf → fwd (zip Ls Lfs) L = Lf.
Proof.
  revert Lfs i. induction Ls as [|L0 Ls' IH]; intros [|Lf0 Lfs'] i Hnd Hndf Hl Hd Hi Hfi; simpl in *; try done; try lia.
  apply NoDup_cons in Hnd as [Hn0 Hnd']. apply NoDup_cons in Hndf as [Hnf0 Hndf'].
  destruct i as [|i]; simpl in *.
  - injection Hi as <-. injection Hfi as <-. rewrite fwd_off.
    + unfold swp. by rewrite decide_True.
    + lia.
    + done.
    + intros Hin. apply (Hd L0); [by right|by left].
  - rewrite (IH Lfs' i Hnd' Hndf' ltac:(lia) ltac:(intros a Ha; specialize (Hd a ltac:(by right)); set_solver) Hi Hfi).
    assert (H1 : Lf ≠ L0) by (intros ->; apply (Hd L0); [right; by eapply elem_of_list_lookup_2|by left]).
    assert (H2 : Lf ≠ Lf0) by (intros ->; apply Hnf0; by eapply elem_of_list_lookup_2).
    unfold swp. by rewrite !decide_False by done.
Qed.

Lemma ren_lookup_zip_off Ls Lfs n : length Ls = length Lfs → n ∉ (NAtom <$> Ls) →
  ren_lookup (zip (NAtom <$> Ls) (NAtom <$> Lfs)) n = n.
Proof.
  revert Lfs. induction Ls as [|L Ls' IH]; intros [|Lf Lfs'] Hl Hn; simpl in *; try done.
  rewrite decide_False by set_solver. apply IH; [lia|set_solver].
Qed.

Lemma ren_atom_zip_off Ls Lfs a : length Ls = length Lfs → a ∉ Ls → ren_atom (zip (NAtom <$> Ls) (NAtom <$> Lfs)) a = a.
Proof.
  intros Hl Ha. unfold ren_atom. rewrite ren_lookup_zip_off; [done|done|]. intros (b & [= ->] & Hb)%elem_of_list_fmap. done.
Qed.

Lemma ren_atom_zip_on Ls Lfs i L Lf : NoDup Ls → length Ls = length Lfs →
  Ls !! i = Some L → Lfs !! i = Some Lf → ren_atom (zip (NAtom <$> Ls) (NAtom <$> Lfs)) L = Lf.
Proof.
  revert Lfs i. induction Ls as [|L0 Ls' IH]; intros [|Lf0 Lfs'] i Hnd Hl Hi Hfi; simpl in *; try done; try lia.
  apply NoDup_cons in Hnd as [Hn0 Hnd']. unfold ren_atom. simpl. destruct i as [|i]; simpl in *.
  - injection Hi as <-. injection Hfi as <-. by rewrite decide_True.
  - rewrite decide_False; [|intros [= ->]; apply Hn0; by eapply elem_of_list_lookup_2].
    exact (IH Lfs' i Hnd' ltac:(lia) Hi Hfi).
Qed.

(** Off the targets, the swaps act as D-Case's renaming. *)
Lemma fwd_ren Ls Lfs a :
  NoDup Ls → NoDup Lfs → length Ls = length Lfs → (∀ a, a ∈ Lfs → a ∉ Ls) →
  a ∉ Lfs → fwd (zip Ls Lfs) a = ren_atom (zip (NAtom <$> Ls) (NAtom <$> Lfs)) a.
Proof.
  intros Hnd Hndf Hlen Hdisj Haf. destruct (decide (a ∈ Ls)) as [Ha|Ha].
  - apply elem_of_list_lookup in Ha as (i & Hi). destruct (lookup_lt_is_Some_2 Lfs i) as [Lf Hfi].
    { rewrite <-Hlen. by eapply lookup_lt_Some. }
    by rewrite (fwd_on Ls Lfs i a Lf Hnd Hndf Hlen Hdisj Hi Hfi), (ren_atom_zip_on Ls Lfs i a Lf Hnd Hlen Hi Hfi).
  - by rewrite fwd_off, ren_atom_zip_off.
Qed.

Lemma shadow_id ns (Γ : Ren) : (∀ n, n ∈ ns → n ∉ Γ.*1) → shadow ns Γ = Γ.
Proof.
  intros H. unfold shadow. induction Γ as [|[a b] Γ IH]; simpl; [done|]. rewrite filter_cons_True.
  - f_equal. apply IH. intros n Hn Hin. apply (H n Hn). by right.
  - simpl. intros Hin. apply (H a Hin). by left.
Qed.

(** ** D-Case's renaming is textual on a body that does not rebind it *)

Lemma ren_lookup_nonatom_gen Γ n :
  Forall (λ ab : Name * Name, ∃ a b, ab = (NAtom a, NAtom b)) Γ → (∀ a, n ≠ NAtom a) → ren_lookup Γ n = n.
Proof.
  induction 1 as [|[a' b'] Γ' (a & b & [= -> ->]) _ IH]; intros Hn; simpl; [done|].
  rewrite decide_False; [by apply IH|]. intros Heq. apply (Hn a). by rewrite Heq.
Qed.

Section atomren.
  Context (Γa : Ren) (HA : Forall (λ ab : Name * Name, ∃ a b, ab = (NAtom a, NAtom b)) Γa).

  Lemma ren_lookup_nonatom n : (∀ a, n ≠ NAtom a) → ren_lookup Γa n = n.
  Proof. by apply ren_lookup_nonatom_gen. Qed.

  Lemma ren_pos_atoms ρ : ren_pos Γa ρ = ρ.
  Proof. destruct ρ as [R π]. unfold ren_pos, ren_region. simpl. rewrite ren_lookup_nonatom; [done|]. by intros a [=]. Qed.

  Lemma ren_loc_atoms l : ren_loc Γa l = am_loc (ren_atom Γa) l.
  Proof. unfold ren_loc, am_loc. by rewrite ren_pos_atoms. Qed.

  Lemma ren_lty_atoms t : ren_lty Γa t = am_lty (ren_atom Γa) t.
  Proof. unfold ren_lty, am_lty. by rewrite ren_loc_atoms. Qed.

  Lemma ren_le_atoms le : ren_le Γa le = am_le (ren_atom Γa) le.
  Proof.
    destruct le; simpl; rewrite ?ren_loc_atoms, ?ren_lty_atoms; try done.
    unfold ren_region. rewrite ren_lookup_nonatom; [done|]. by intros a [=].
  Qed.

  Lemma ren_val_atoms v : ren_val Γa v = am_val (ren_atom Γa) v.
  Proof.
    destruct v as [x|l]; simpl; [|by rewrite ren_loc_atoms]. unfold ren_var. rewrite ren_lookup_nonatom; [done|].
    by intros a [=].
  Qed.

  (** With no binder of [e] in [dom Γa], the lexical renaming is the
      textual one: no shadowing applies, and every binder is fixed. *)
  Theorem rn_atoms_textual e : (∀ n, n ∈ expr_binders e → n ∉ Γa.*1) → rn Γa e = am_expr (ren_atom Γa) e.
  Proof.
    assert (Hfix : ∀ a, NAtom a ∉ Γa.*1 → ren_atom Γa a = a).
    { intros a Ha. unfold ren_atom. clear -Ha. induction Γa as [|[a' b'] Γ IH]; simpl in *; [done|].
      rewrite decide_False by set_solver. apply IH. set_solver. }
    induction e using Expr_ind' with
      (Q := λ p, (∀ n, n ∈ pat_binders_names p → n ∉ Γa.*1) → rn_pat Γa p = am_pat (ren_atom Γa) p);
      simpl; intros Hb.
    - by rewrite ren_val_atoms.
    - f_equal; apply list_fmap_ext; intros; [apply ren_loc_atoms|apply ren_val_atoms].
    - rewrite ren_loc_atoms. f_equal. apply list_fmap_ext. intros. apply ren_val_atoms.
    - rewrite ren_lty_atoms, shadow_id, IHe1, IHe2; [done| | |]; [intros n Hn; apply Hb; set_solver..|].
      intros n ->%elem_of_list_singleton. intros (ab & Hab & Hin)%elem_of_list_fmap.
      rewrite Forall_forall in HA. destruct (HA ab Hin) as (a & b & ->). done.
    - rewrite shadow_id, IHe, ren_le_atoms; [|intros n Hn; apply Hb; set_solver|].
      + f_equal. unfold am_loc. rewrite ren_pos_atoms. f_equal. rewrite Hfix; [done|]. apply Hb. by left.
      + intros n ->%elem_of_list_singleton. apply Hb. by left.
    - rewrite shadow_id, IHe; [done|intros n Hn; apply Hb; set_solver|].
      intros n ->%elem_of_list_singleton. intros (ab & Hab & Hin)%elem_of_list_fmap.
      rewrite Forall_forall in HA. destruct (HA ab Hin) as (a & b & ->). done.
    - rewrite ren_val_atoms. f_equal. induction H as [|p pats Hp _ IHp]; simpl; [done|].
      simpl in Hb. f_equal; [apply Hp; intros n Hn; apply Hb; set_solver|apply IHp; intros n Hn; apply Hb; set_solver].
    - rewrite shadow_id, IHe; [| |].
      + f_equal. apply list_fmap_ext. intros i [x t] Hi. unfold rn_binder, am_binder, am_lty, am_loc. simpl.
        rewrite ren_pos_atoms, Hfix; [done|]. apply Hb. apply elem_of_app. left.
        apply elem_of_list_join. exists [NVar x; NAtom (loc_atom (lty_loc t))]. split; [by right; left|].
        apply elem_of_list_fmap. exists (x, t). split; [done|]. by eapply elem_of_list_lookup_2.
      + intros n Hn. apply Hb. apply elem_of_app. by right.
      + intros n Hn. apply Hb. apply elem_of_app. left. done.
  Qed.
End atomren.

(** ** The identity atom map *)

Lemma am_loc_id l : am_loc (λ a, a) l = l.
Proof. by destruct l. Qed.

Lemma am_lty_id t : am_lty (λ a, a) t = t.
Proof. destruct t. unfold am_lty. by rewrite am_loc_id. Qed.

Lemma am_le_id le : am_le (λ a, a) le = le.
Proof. destruct le; simpl; by rewrite ?am_loc_id, ?am_lty_id. Qed.

Lemma am_tenv_id Γ : am_tenv (λ a, a) Γ = Γ.
Proof. apply map_eq. intros x. unfold am_tenv. rewrite lookup_fmap. destruct (Γ !! x); simpl; [by rewrite am_lty_id|done]. Qed.

Lemma am_locset_id X : am_locset (λ a, a) X = X.
Proof.
  apply leibniz_equiv. intros l. unfold am_locset. rewrite elem_of_map. split.
  - intros (y & -> & Hy). by rewrite am_loc_id.
  - intros Hl. exists l. by rewrite am_loc_id.
Qed.

Lemma am_cenv_id C : am_cenv (λ a, a) C = C.
Proof.
  apply map_eq. intros k. rewrite <-(am_loc_id k) at 1. rewrite am_cenv_inj.
  - destruct (C !! k); simpl; [by rewrite am_le_id|done].
  - intros k2 _. by rewrite !am_loc_id.
Qed.

Lemma am_alctx_id Ω : AlCtxEq (am_alctx (λ a, a) Ω) Ω.
Proof.
  split_and!; simpl; [|apply am_locset_id|apply am_locset_id].
  intros R. unfold am_aenv. rewrite lookup_fmap. destruct (ac_A Ω !! R) as [[|F]|]; simpl; try done.
  intros π. unfold am_fam. by destruct (F π).
Qed.

Lemma am_tyctx_id G : am_tyctx (λ a, a) G = G.
Proof. destruct G. unfold am_tyctx. simpl. by rewrite am_tenv_id, am_locset_id, am_cenv_id. Qed.

(** ** D-Case *)

Lemma vsub_empty : (∀ e, vsub ∅ e = e) ∧ (∀ p, vsub_pat ∅ p = p).
Proof.
  assert (Hv : ∀ w, sv ∅ w = w) by (intros [z|l]; [simpl; by rewrite lookup_empty|done]).
  apply (Expr_mutind (λ e, vsub ∅ e = e) (λ p, vsub_pat ∅ p = p)); simpl.
  - intros w. by rewrite Hv.
  - intros f locs args. f_equal. rewrite <-(list_fmap_id args) at 2. apply list_fmap_ext. intros. apply Hv.
  - intros K l args. f_equal. rewrite <-(list_fmap_id args) at 2. apply list_fmap_ext. intros. apply Hv.
  - intros z t e1 e2 IH1 IH2. by rewrite delete_empty, IH1, IH2.
  - intros l le e IH. by rewrite IH.
  - intros R τ e IH. by rewrite IH.
  - intros w pats IH. rewrite Hv. f_equal. induction IH as [|p ps IHp _ IHps]; simpl; [done|]. by rewrite IHp, IHps.
  - intros K bs e IH. f_equal. rewrite <-IH at 2. f_equal. induction (bs.*1) as [|a xs IHx]; simpl; [done|].
    by rewrite IHx, delete_empty.
Qed.

(** [tsubst] at a location value is [vsub]: no binder is renamed. *)
Lemma tsubst_loc x l e : tsubst x (VLoc l) e = vsub {[x := VLoc l]} e.
Proof.
  unfold tsubst. rewrite <-(proj1 (vs_nil (λ z, z))).
  symmetry. refine (proj1 (vs_ts x (VLoc l) (tsub_fresh x (VLoc l) e) [] (λ z, z) _ _) e true false [] _).
  - intros z. split; [set_solver|done].
  - intros z Hz. set_solver.
  - intros z. split; [set_solver|by intros [? _]].
Qed.

Lemma FreshCtx_static a G Ω : FreshCtx a G Ω → ¬ StaticOcc G Ω a.
Proof. unfold FreshCtx, StaticOcc, Fresh, AFresh. tauto. Qed.

Lemma pat_names_case v pats κ p n : pats !! κ = Some p → n ∈ pat_names p → n ∈ expr_names (ECase v pats).
Proof.
  intros Hp Hn. simpl. apply elem_of_app. right. apply elem_of_list_join. exists (pat_names p). split; [done|].
  apply elem_of_list_In, in_map_iff. exists p. split; [done|]. apply elem_of_list_In. by eapply elem_of_list_lookup_2.
Qed.

Lemma bind_vars_snoc Γ bs b : bind_vars Γ (bs ++ [b]) = <[b.1 := b.2]> (bind_vars Γ bs).
Proof. unfold bind_vars. by rewrite foldl_app. Qed.

Section case.
  Context (DD : Decls) (FD : list FunDecl).

  (** lem:subst-val, once per binder, at location values. *)
  Lemma subst_binders Θ Σ C Ω t Ω' bs : ∀ Γ e,
    NoDup bs.*1 →
    (∀ b, b ∈ bs → lty_loc b.2 ∈ Σ ∧ TyAt DD Θ (loc_pos (lty_loc b.2)) (lty_ty b.2)) →
    (∀ y s, Γ !! y = Some s → lty_loc s ∈ Σ) →
    Typing DD FD (JExp (MkEJ Θ (MkTyCtx (bind_vars Γ bs) Σ C) Ω e t Ω')) →
    Typing DD FD (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω
      (vsub (list_to_map (zip bs.*1 ((λ b : Var * LTy, VLoc (lty_loc b.2)) <$> bs))) e) t Ω')).
  Proof.
    induction bs as [|b bs IH] using rev_ind; intros Γ e Hnd Hb HΓ He.
    - simpl. by rewrite (proj1 vsub_empty).
    - rewrite bind_vars_snoc in He. rewrite fmap_app in Hnd. simpl in Hnd.
      apply NoDup_app in Hnd as (Hnd & Hdis & _).
      assert (Hbin : b.1 ∉ bs.*1) by (intros Hin; apply (Hdis b.1 Hin); by left).
      assert (Hv : Typing DD FD (JExp (MkEJ Θ (MkTyCtx (bind_vars Γ bs) Σ C) Ω (EVal (VLoc (lty_loc b.2))) b.2 Ω))).
      { apply T_ConcLoc. simpl. destruct (Hb b ltac:(set_solver)) as [HS HT]. split_and!; try done; reflexivity. }
      assert (HΓ' : ∀ y s, bind_vars Γ bs !! y = Some s → lty_loc s ∈ Σ).
      { intros y s Hy. apply bind_vars_entries in Hy as [Hy|(b' & Hb' & <-)]; [by eapply HΓ|]. apply Hb. set_solver. }
      pose proof (lem_subst_val DD FD Θ (bind_vars Γ bs) Σ C Ω b.1 b.2 e t Ω' (VLoc (lty_loc b.2)) He Hv HΓ') as Hs.
      rewrite tsubst_loc in Hs.
      pose proof (IH Γ _ Hnd ltac:(intros b' Hb'; apply Hb; set_solver) HΓ Hs) as Hres.
      rewrite (proj1 vsub_union_loc) in Hres.
      2:{ intros z u (_ & <-)%lookup_singleton_Some. by eexists. }
      enough (Heq : ({[b.1 := VLoc (lty_loc b.2)]} ∪ list_to_map (zip bs.*1 ((λ b : Var * LTy, VLoc (lty_loc b.2)) <$> bs))
                     : gmap Var Val) =
                    list_to_map (zip (bs ++ [b]).*1 ((λ b : Var * LTy, VLoc (lty_loc b.2)) <$> bs ++ [b])))
        by (rewrite <-Heq; exact Hres).
      rewrite !fmap_app. simpl. rewrite zip_app' by (by rewrite !length_fmap). rewrite list_to_map_app. simpl.
      rewrite insert_empty. apply map_union_comm. apply map_disjoint_singleton_l_2.
      apply not_elem_of_list_to_map_1. rewrite fst_zip by (rewrite !length_fmap; lia). done.
  Qed.

  (** The clause annotation atoms of a clause reach neither its result
      type nor the shared outputs. This is the one obligation [dcase_bridge]
      takes rather than derives. The source obtains it from lem:nursery,
      the [U]- and [A]-writing rules and lem:result-loc, read at the
      invariant's store well-formedness. *)
  Definition CaseAtomsFixed (pats : list Pat) (t : LTy) (Ω' : AlCtx) : Prop :=
    ∀ κ K bs eκ, pats !! κ = Some (PClause K bs eκ) → ∀ L, L ∈ binder_atoms bs →
      NAtom L ∉ lty_names t ∧ ¬ OutOcc Ω' (NAtom L).
End case.


Section dcase.
  Context (DD : Decls) (FD : list FunDecl).

  (** D-Case's typed bridge. The reduct is typed at the redex's [Θ], [Γ],
      [C], input, located type [t] and outputs [Ω'], against
      [Σ'' = Σ ∪ Ls]. Here [Ls] are the fresh field locations: each one's
      atom is a fresh pick of the transition, and each is bound in the
      post-state's location map. *)
  (** The typed reduct at the step's own data: the fresh locations exactly
      [L_{f,h}^{ρ_h}], in binder order, and the [osub] reduct the plain value
      substitution, the substituted values being locations and no binder
      among their names. The substitution passes [osub]'s syntactic test
      [SafeAR], so the representative takes its first branch. *)
  Theorem dcase_reduct_typed_safe Θ S M E Γ Σ C Ω ls pats t Ω' tr K τ τs κ bs eκ n m Lfs θ :
    WfDecl DD → TValid DD FD tr → ClauseComplete tr →
    tconcl tr = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ECase (VLoc ls) pats) t Ω') →
    (∀ y s, Γ !! y = Some s → lty_loc s ∈ Σ) →
    Grounded (MkTyCtx Γ Σ C) Ω M (fill E (ECase (VLoc ls) pats)) FD →
    CaseAtomsFixed pats t Ω' →
    pats !! κ = Some (PClause K bs eκ) → n = length τs → length bs = n → m = num_factored τs τ →
    (∀ h b, bs !! h = Some b →
       τs !! h = Some (lty_ty b.2) ∧ loc_pos (lty_loc b.2) = case_pos (loc_pos ls) K m (h + 1)) →
    length Lfs = n → FreshPicks Θ S M E (ECase (VLoc ls) pats) FD (NAtom <$> Lfs) → NoDup (binder_atoms bs) →
    vec_subst bs.*1 (case_vals Lfs (case_poss (loc_pos ls) K m n)) = Some θ →
    SafeAR θ (rn (case_ren bs Lfs) eκ) ∧
    osub (footprint FD Θ S M E (ECase (VLoc ls) pats) ++ (NAtom <$> Lfs)) θ (rn (case_ren bs Lfs) eκ) =
      vsub θ (rn (case_ren bs Lfs) eκ) ∧
    Typing DD FD (JExp (MkEJ Θ (MkTyCtx Γ (Σ ∪ list_to_set (zip_with MkLoc Lfs (case_poss (loc_pos ls) K m n))) C) Ω
      (vsub θ (rn (case_ren bs Lfs) eκ)) t Ω')).
  Proof.
    intros Hwf Hv Hcc Hc HΓ Hgr Hfix Hκ Hn Hbn Hm Hpos HLn Hfp Hnda Hθ.
    set (G := MkTyCtx Γ Σ C) in *.
    (* the tree: T-Case, its scrutinee, the selected clause, its body *)
    destruct (tinv_case tr _ _ _ _ _ _ _ Hv Hc) as (s & ks & Htr & _ & Hlen & (k0 & Hk0 & Hv0 & Hp0) & Hcl).
    apply ExpPrem_inv in Hp0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & _ & _ & _ & _).
    destruct (tinv_concloc k0 _ _ _ _ _ _ Hv0 Hc0) as (_ & Hcl0). simpl in Hcl0.
    destruct Hcl0 as (Hsl & HlsΣ & HTs & _).
    destruct (lookup_lt_is_Some_2 ks (Datatypes.S κ)) as [kc Hkc].
    { rewrite Hlen. apply lookup_lt_Some in Hκ. lia. }
    destruct (Hcl κ _ kc Hκ Hkc) as (Hvc & Hpc).
    apply PatPrem_inv in Hpc as (Gc & Ac & Nc & Uc & Oc & Hcc' & <- & HAc & <- & <- & HOc).
    destruct (tinv_pattern kc _ _ _ _ _ _ _ _ _ _ _ Hvc Hcc') as (kb & Hkc_eq & Hrp & Hvb & Hpb).
    apply ExpPrem_inv in Hpb as (Gb & Ab & Nb & Ub & Ob & Hcb & <- & HAb & <- & <- & HOb).
    assert (Hccb : ClauseComplete kb).
    { subst tr. pose proof (ClauseComplete_child _ ks (Datatypes.S κ) kc Hcc Hkc) as Hcckc. subst kc.
      exact (ClauseComplete_child _ [kb] 0 kb Hcckc eq_refl). }
    simpl in Hrp. destruct Hrp as (HInC & Hfr & HndA & HndV & Hneq & Hposp).
    (* the atoms *)
    set (Ls := binder_atoms bs) in *.
    assert (HndLf : NoDup Lfs) by (destruct Hfp as [Hnd _]; by eapply NoDup_fmap_1).
    assert (HlenL : length Ls = length Lfs) by (unfold Ls, binder_atoms; rewrite length_fmap; lia).
    assert (HfrT : ∀ L, L ∈ Lfs → NAtom L ∉ transition_names S M (fill E (ECase (VLoc ls) pats)) FD).
    { intros L HL. destruct Hfp as [_ Hf]. rewrite Forall_forall in Hf.
      destruct (Hf (NAtom L) ltac:(by apply elem_of_list_fmap_1)) as [Hf' _]. exact Hf'. }
    assert (HfrE : ∀ L, L ∈ Lfs → NAtom L ∉ expr_names (ECase (VLoc ls) pats)).
    { intros L HL Hin. apply (HfrT L HL). unfold transition_names. apply elem_of_app. right. apply elem_of_app. right.
      apply elem_of_app. left. by apply expr_names_fill. }
    assert (HfrG : ∀ L, L ∈ Lfs → ¬ StaticOcc G Ω (NAtom L)).
    { intros L HL Hst. apply (HfrT L HL). pose proof (Hgr (NAtom L) ltac:(done) Hst) as Hin.
      unfold transition_names. set_solver. }
    assert (HLsE : ∀ L, L ∈ Ls → NAtom L ∈ expr_names (ECase (VLoc ls) pats)).
    { intros L HL. apply (pat_names_case _ _ κ (PClause K bs eκ)); [done|]. simpl. apply elem_of_app. left.
      unfold Ls, binder_atoms in HL. apply elem_of_list_fmap in HL as (b & -> & Hb).
      apply elem_of_list_join. exists (NVar b.1 :: lty_names b.2). split; [right; by left|].
      apply elem_of_list_fmap. by exists b. }
    assert (Hdisj : ∀ a, a ∈ Lfs → a ∉ Ls) by (intros a Ha HaL; exact (HfrE a Ha (HLsE a HaL))).
    assert (HLsG : ∀ L, L ∈ Ls → ¬ StaticOcc G Ω (NAtom L)).
    { intros L HL. unfold Ls, binder_atoms in HL. apply elem_of_list_fmap in HL as (b & -> & Hb).
      apply elem_of_list_lookup in Hb as (h & Hh). intros Hst. apply (FreshCtx_static _ _ _ (Hfr h b Hh)).
      apply (StaticOcc_same (MkTyCtx Γ Σ C) _ Ω); [|exact Hst]. split_and!; simpl; [done|done|done]. }
    set (F := fwd (zip Ls Lfs)).
    assert (HFfix : ∀ L, ¬ (L ∈ Lfs) → ¬ (L ∈ Ls) → F L = L) by (intros; by apply fwd_off).
    (* the atom stage *)
    assert (HvF : TValid DD FD (am_tree F kb)).
    { apply (TValid_am (f := F) (g := bwd (zip Ls Lfs))); [done|by rewrite Hcb]. }
    pose proof (tree_Typing _ HvF) as HtF. rewrite tconcl_am, Hcb in HtF. simpl in HtF.
    pose proof (tree_Typing _ Hvb) as Htb. rewrite Hcb in Htb.
    (* the components *)
    destruct (am_static_agree F (λ a, a) G Ω) as [HG HΩ].
    { intros L HL. apply HFfix; [intros H; exact (HfrG L H HL)|intros H; exact (HLsG L H HL)]. }
    rewrite am_tyctx_id in HG. unfold G, am_tyctx in HG. simpl in HG. injection HG as HΓF HΣF HCF.
    set (bs' := am_binder F <$> bs).
    assert (HGb : am_tyctx F (MkTyCtx (bind_vars Γ bs) (bind_locs Σ bs) C) =
                  MkTyCtx (bind_vars Γ bs') (bind_locs Σ bs') C).
    { unfold am_tyctx. simpl. by rewrite am_bind_vars, am_bind_locs, HΓF, HΣF, HCF. }
    assert (HΩb : AlCtxEq (am_alctx F (MkAlCtx Ab (ac_N Ω) (ac_U Ω))) Ω).
    { etransitivity.
      - apply (AlCtxEq_am (f := F) _ Ω). split_and!; simpl; [|done|done].
        etransitivity; [symmetry; exact HAb|symmetry; exact HAc].
      - etransitivity; [exact HΩ|apply am_alctx_id]. }
    assert (Htfix : am_lty F t = t).
    { rewrite (am_lty_agree F (λ a, a)); [apply am_lty_id|]. intros L HL.
      apply HFfix.
      - intros HLf. destruct (result_atoms tr _ _ _ _ _ _ Hv Hcc Hc L HL) as [H|H];
          [exact (HfrE L HLf H)|exact (HfrG L HLf H)].
      - intros HLs. exact (proj1 (Hfix κ K bs eκ Hκ L HLs) HL). }
    assert (HOfix : AlCtxEq (am_alctx F Ob) Ω').
    { rewrite (am_alctx_agree F (λ a, a)); [rewrite am_alctx_id; by rewrite <-HOb, <-HOc|]. intros L HL.
      assert (HL' : OutOcc Ω' (NAtom L)) by (eapply OutOcc_proper; [|exact HL]; by rewrite HOc, HOb).
      apply HFfix.
      - intros HLf. destruct (lem_output_atoms tr _ _ _ _ _ _ Hwf Hv Hcc Hc L HL') as [H|H];
          [exact (HfrE L HLf H)|exact (HfrG L HLf H)].
      - intros HLs. exact (proj2 (Hfix κ K bs eκ Hκ L HLs) HL'). }
    (* the subject *)
    assert (HA : Forall (λ ab : Name * Name, ∃ a b, ab = (NAtom a, NAtom b)) (case_ren bs Lfs)).
    { apply Forall_forall. intros [a b] Hab. unfold case_ren in Hab.
      apply elem_of_zip_l in Hab as Ha'. apply elem_of_zip_r in Hab as Hb'.
      apply elem_of_list_fmap in Ha' as (a0 & -> & _). apply elem_of_list_fmap in Hb' as (b0 & -> & _). by exists a0, b0. }
    assert (Hbnd : ∀ nb, nb ∈ expr_binders eκ → nb ∉ (case_ren bs Lfs).*1).
    { intros nb Hnb. unfold case_ren. rewrite fst_zip by (rewrite !length_fmap; change (binder_atoms bs) with Ls; lia).
      intros (L & -> & HL)%elem_of_list_fmap.
      apply (typed_binders_fresh DD FD _ Htb (NAtom L) Hnb); [by intros z [=]|].
      unfold Ls, binder_atoms in HL. apply elem_of_list_fmap in HL as (b & -> & Hb).
      apply elem_of_locset_names. exists (lty_loc b.2). split; [|by left].
      unfold bind_locs. apply elem_of_union_r, elem_of_list_to_set, elem_of_list_fmap. by exists b. }
    assert (HeF : am_expr F eκ = rn (case_ren bs Lfs) eκ).
    { rewrite (rn_atoms_textual _ HA eκ Hbnd). apply am_expr_agree. intros L HL. apply fwd_ren; try done.
      intros HLf. apply (HfrE L HLf). apply (pat_names_case _ _ κ (PClause K bs eκ)); [done|]. simpl.
      apply elem_of_app. by right. }
    unfold am_ej in HtF. cbn [ej_theta ej_ty ej_in ej_e ej_t ej_out] in HtF. rewrite HGb, HeF, Htfix in HtF.
    assert (Hbody : Typing DD FD (JExp (MkEJ Θ (MkTyCtx (bind_vars Γ bs') (bind_locs Σ bs') C) Ω
                      (rn (case_ren bs Lfs) eκ) t Ω'))).
    { eapply Typing_proper; [exact HtF|]. simpl. split_and!; try done. }
    (* the value stage *)
    assert (Hb1 : bs'.*1 = bs.*1) by (unfold bs'; rewrite <-list_fmap_compose; apply list_fmap_ext; by intros ? [] _).
    assert (HbTy : ∀ b, b ∈ bs' → lty_loc b.2 ∈ bind_locs Σ bs' ∧ TyAt DD Θ (loc_pos (lty_loc b.2)) (lty_ty b.2)).
    { intros b Hb. split.
      - unfold bind_locs. apply elem_of_union_r, elem_of_list_to_set, elem_of_list_fmap. by exists b.
      - unfold bs' in Hb. apply elem_of_list_fmap in Hb as (b0 & -> & Hb0). apply elem_of_list_lookup in Hb0 as (h & Hh).
        simpl. try rewrite am_loc_pos.
        assert (Hsc : LtyCoherent DD Θ s).
        { destruct HTs as (τR & HR & Ht). exists τR. rewrite Hsl. split_and!; [done| |done]. by eapply TypeAt_PathOf. }
        assert (Hτh : ((λ b : Var * LTy, lty_ty b.2) <$> bs) !! h = Some (lty_ty b0.2)) by (by rewrite list_lookup_fmap, Hh).
        destruct (binder_coherent Θ s K _ h (lty_ty b0.2) (loc_pos (lty_loc b0.2)) Hwf Hsc HInC Hτh (Hposp h b0 Hh)
          (loc_atom (lty_loc b0.2))) as (τR & HR & _ & Ht).
        exists τR. by split. }
    pose proof (subst_binders DD FD Θ (bind_locs Σ bs') C Ω t Ω' bs' Γ _ ltac:(by rewrite Hb1) HbTy
      ltac:(intros y s0 Hy; unfold bind_locs; apply elem_of_union_l; by eapply HΓ) Hbody) as Hres.
    (* the reduct *)
    assert (HLs : zip_with MkLoc Lfs (case_poss (loc_pos ls) K m n) = (λ b : Var * LTy, lty_loc b.2) <$> bs').
    { apply list_eq. intros h. unfold bs'. rewrite lookup_zip_with, !list_lookup_fmap.
      destruct (decide (h < n)) as [Hh|Hh].
      - destruct (lookup_lt_is_Some_2 bs h) as [b Eb]; [lia|]. destruct (lookup_lt_is_Some_2 Lfs h) as [Lf HLf]; [lia|].
        rewrite Eb, HLf. unfold case_poss. rewrite list_lookup_fmap, lookup_seq_lt by done. simpl.
        destruct (Hpos h b Eb) as [_ Hp]. unfold am_loc. f_equal.
        assert (HLh : Ls !! h = Some (loc_atom (lty_loc b.2))) by (unfold Ls, binder_atoms; by rewrite list_lookup_fmap, Eb).
        assert (HF : F (loc_atom (lty_loc b.2)) = Lf) by exact (fwd_on Ls Lfs h _ Lf HndA HndLf HlenL Hdisj HLh HLf).
        rewrite HF, Hp. f_equal. f_equal. lia.
      - rewrite (lookup_ge_None_2 bs h) by lia. rewrite (lookup_ge_None_2 Lfs h) by lia. done. }
    assert (Hcv : case_vals Lfs (case_poss (loc_pos ls) K m n) = VLoc <$> zip_with MkLoc Lfs (case_poss (loc_pos ls) K m n)).
    { apply list_eq. intros h. unfold case_vals. rewrite list_lookup_fmap, !lookup_zip_with.
      destruct (Lfs !! h), (case_poss (loc_pos ls) K m n !! h); done. }
    unfold vec_subst in Hθ. destruct (decide _) as [_|]; [|discriminate]. injection Hθ as <-.
    rewrite Hcv, HLs, <-list_fmap_compose, <-Hb1.
    change (VLoc ∘ (λ b : Var * LTy, lty_loc b.2)) with (λ b : Var * LTy, VLoc (lty_loc b.2)).
    set (θ' := list_to_map (zip bs'.*1 ((λ b : Var * LTy, VLoc (lty_loc b.2)) <$> bs')) : gmap Var Val) in *.
    assert (Hθv : ∀ x u, θ' !! x = Some u → ∃ b, b ∈ bs' ∧ u = VLoc (lty_loc b.2)).
    { intros x u Hxu. apply elem_of_list_to_map_2, elem_of_zip_r, elem_of_list_fmap in Hxu as (b & -> & Hb). by exists b. }
    assert (Hsafe : SafeAR θ' (rn (case_ren bs Lfs) eκ)).
    { apply Forall_forall. intros nb Hnb Hsub. exfalso.
      rewrite (proj1 (proj1 rn_binders_calls eκ (case_ren bs Lfs))) in Hnb.
      apply elem_of_sub_names in Hsub as (x & u & Hxu & Hu). destruct (Hθv x u Hxu) as (b & Hb & ->).
      unfold bs' in Hb. apply elem_of_list_fmap in Hb as (b0 & -> & Hb0). simpl in Hu.
      unfold val_names, loc_names, pos_names, am_loc in Hu. simpl in Hu.
      apply elem_of_cons in Hu as [->|Hu].
      - assert (HL0 : loc_atom (lty_loc b0.2) ∈ Ls) by (unfold Ls, binder_atoms; apply elem_of_list_fmap; by exists b0).
        apply elem_of_list_lookup in HL0 as (h & Hh). destruct (lookup_lt_is_Some_2 Lfs h) as [Lf HLf].
        { rewrite <-HlenL. by eapply lookup_lt_Some. }
        assert (HF : F (loc_atom (lty_loc b0.2)) = Lf) by exact (fwd_on Ls Lfs h _ Lf HndA HndLf HlenL Hdisj Hh HLf).
        rewrite HF in Hnb.
        apply (HfrE Lf); [by eapply elem_of_list_lookup_2|]. apply (pat_names_case _ _ κ (PClause K bs eκ)); [done|].
        simpl. apply elem_of_app. right. by apply expr_binders_names.
      - apply elem_of_list_singleton in Hu as ->.
        apply (typed_binders_fresh DD FD _ Htb _ Hnb); [by intros z [=]|].
        apply elem_of_locset_names. exists (lty_loc b0.2). split; [|by right; left].
        unfold bind_locs. apply elem_of_union_r, elem_of_list_to_set, elem_of_list_fmap. by exists b0. }
    assert (Hred : osub (footprint FD Θ S M E (ECase (VLoc ls) pats) ++ (NAtom <$> Lfs)) θ' (rn (case_ren bs Lfs) eκ)
                   = vsub θ' (rn (case_ren bs Lfs) eκ)).
    { unfold osub. rewrite decide_True by done. apply vrep_nil. intros x u Hxu. destruct (Hθv x u Hxu) as (b & _ & ->).
      by eexists. }
    split_and!; [exact Hsafe|exact Hred|exact Hres].
  Qed.

  (** The same without the [SafeAR] conjunct: the plain substitution and the
      typed reduct. *)
  Corollary dcase_reduct_typed Θ S M E Γ Σ C Ω ls pats t Ω' tr K τ τs κ bs eκ n m Lfs θ :
    WfDecl DD → TValid DD FD tr → ClauseComplete tr →
    tconcl tr = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ECase (VLoc ls) pats) t Ω') →
    (∀ y s, Γ !! y = Some s → lty_loc s ∈ Σ) →
    Grounded (MkTyCtx Γ Σ C) Ω M (fill E (ECase (VLoc ls) pats)) FD →
    CaseAtomsFixed pats t Ω' →
    pats !! κ = Some (PClause K bs eκ) → n = length τs → length bs = n → m = num_factored τs τ →
    (∀ h b, bs !! h = Some b →
       τs !! h = Some (lty_ty b.2) ∧ loc_pos (lty_loc b.2) = case_pos (loc_pos ls) K m (h + 1)) →
    length Lfs = n → FreshPicks Θ S M E (ECase (VLoc ls) pats) FD (NAtom <$> Lfs) → NoDup (binder_atoms bs) →
    vec_subst bs.*1 (case_vals Lfs (case_poss (loc_pos ls) K m n)) = Some θ →
    osub (footprint FD Θ S M E (ECase (VLoc ls) pats) ++ (NAtom <$> Lfs)) θ (rn (case_ren bs Lfs) eκ) =
      vsub θ (rn (case_ren bs Lfs) eκ) ∧
    Typing DD FD (JExp (MkEJ Θ (MkTyCtx Γ (Σ ∪ list_to_set (zip_with MkLoc Lfs (case_poss (loc_pos ls) K m n))) C) Ω
      (vsub θ (rn (case_ren bs Lfs) eκ)) t Ω')).
  Proof. intros. eapply proj2, dcase_reduct_typed_safe; eassumption. Qed.

  Theorem dcase_bridge Θ S M E Γ Σ C Ω ls pats t Ω' tr Θ' S' M' r' :
    WfDecl DD → TValid DD FD tr → ClauseComplete tr →
    tconcl tr = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ECase (VLoc ls) pats) t Ω') →
    (∀ y s, Γ !! y = Some s → lty_loc s ∈ Σ) →
    Grounded (MkTyCtx Γ Σ C) Ω M (fill E (ECase (VLoc ls) pats)) FD →
    CaseAtomsFixed pats t Ω' →
    BasicStep DD FD Θ S M E (ECase (VLoc ls) pats) Θ' S' M' r' →
    Θ' = Θ ∧ S' = S ∧
    ∃ Ls : list Loc,
      (∀ l, l ∈ Ls → FreshForTransition Θ S M E (ECase (VLoc ls) pats) FD (NAtom (loc_atom l)) ∧ is_Some (M' !! l)) ∧
      Typing DD FD (JExp (MkEJ Θ (MkTyCtx Γ (Σ ∪ list_to_set Ls) C) Ω r' t Ω')).
  Proof.
    intros Hwf Hv Hcc Hc HΓ Hgr Hfix Hs.
    apply inv_case in Hs as (ls' & i & CF & K & τ & τs & κ & bs & eκ & n & m & p & d & g & f & τf & cj & Lfs & θ & Hrest).
    destruct Hrest as (Hls & _ & _ & _ & Hκ & _ & Hn & Hbn & Hm & _ & _ & _ & _ & _ & _ & _ & _ & Hpos & HLn & Hfp &
      Hnda & Hθ & -> & -> & HM & ->).
    injection Hls as <-. split; [done|]. split; [done|].
    destruct (dcase_reduct_typed Θ S M E Γ Σ C Ω ls pats t Ω' tr K τ τs κ bs eκ n m Lfs θ Hwf Hv Hcc Hc HΓ Hgr Hfix Hκ Hn
      Hbn Hm Hpos HLn Hfp Hnda Hθ) as [Hred Hres].
    rewrite Hred. exists (zip_with MkLoc Lfs (case_poss (loc_pos ls) K m n)). split; [|exact Hres].
    intros l Hl. split.
    - apply elem_of_lookup_zip_with in Hl as (h & L & ρ & -> & HL & _). simpl.
      destruct Hfp as [_ Hf]. rewrite Forall_forall in Hf. apply Hf, elem_of_list_fmap_1. by eapply elem_of_list_lookup_2.
    - rewrite HM. apply lookup_union_is_Some. left. rewrite <-elem_of_dom, dom_list_to_map_L, elem_of_list_to_set.
      by rewrite case_binds_keys by (rewrite ?length_case_poss, ?length_case_starts; lia).
  Qed.
End dcase.
