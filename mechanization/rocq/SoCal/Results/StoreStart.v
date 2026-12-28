(** * The runtime map and store across D-LetLoc-Start

    Lean [Results/StoreStart.lean] ([start_mres_new], [start_mres_intro],
    [zero_proj_idx], [StoreWF.start]) and the start item of
    [Results/AllocPosStep.lean] ([lem_allocpos_step]). TeX: the paragraphs
    "Formation" through "The sort of the components" of
    lem:preservation-ls's proof, and lem:allocpos-step, item allocstep:start.

    D-LetLoc-Start binds the fresh atom [L_f] at the root of [R]:
    [M' = M[L_f^R ↦ c]], with [c] the step's own zero-cursor witness
    ([IsZeroCursor DD τ c], [Θ(R) = τ]); [S] and [Θ] do not move. The
    components become [C[L_f^R ↦ start R τ]], [A[R ↦ L_f const]] and
    [N ∪ {L_f^{R.π} | π ∈ paths(τ_R)}] (the last by membership); [Σ] and
    [U] are carried.

    - Resolutions ([start_mres_*]): a resolution on [L_f] is the projection
      of [c] along a path of [τ], at index [0]; every resolution on another
      atom is [M]'s.
    - lem:allocpos-step, item start ([lem_allocpos_step_start]): the
      allocated positions gain exactly [R]'s family; under [A(R) = φ] and
      awf:unstarted the two parts are disjoint
      ([lem_allocpos_step_start_disjoint]). Neither formation nor [⊢data]
      is used.
    - The write log carries over, and no event of [S] stands at the family
      ([start_wlog], [start_no_event], [start_written_empty],
      [start_max_idx]).
    - Formation ([start_mwf]): [M]'s typed keys and distinct key atoms.
    - The fourteen clauses ([storewf_start]), one lemma each. The atom [L_f]
      is absent from [M], [Σ], [C] (keys and sources), [A], [N] and [U].
      Every clause reads a location on another atom as before
      ([SoCal.Results.MapFresh]). At the family: no cell is written
      (awf:unstarted and the write log), the only resolved location at a
      family position is the member on [L_f] (awf:unstarted), its frontier
      and its boundary are both the projection of [c] (it is pending), and
      [C]'s new entry is a [start] form, which names no source, so chains,
      sources, field links and chain roots are [C]'s. Member-front is the
      universal clause: the boundary and frontier are exhibited, and the
      inequality is shown at every witness. No frontier totality is used.

    Hypotheses of [storewf_start]: the write log at [M] (for the family's
    unwritten cells), the old store well-formedness, [A(R) = φ],
    [Θ(R) = τ], the zero cursor, and the six freshness conditions on [L_f].
    [⊢data] is not used and is not a hypothesis. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax Names
  Envs Resolve Results.Resolve StoreView Traversal Typing Chains Results.Chains Alloc Results.Alloc StoreWF
  Results.AllocPosCone Results.MapFresh.

(** ** The zero cursor's projections *)

Section zero.
  Context {DD : Decls}.

  Lemma zero_proj_allzero τ c π c' : IsZeroCursor DD τ c → proj c π = Some c' → AllZero c'.
  Proof.
    intros Hz Hp π' c'' Hp'. apply (AllZero_iff_IsZeroCursor τ c (IsZeroCursor_IsCursor _ _ Hz)) in Hz.
    apply (Hz (π ++ π')). rewrite proj_app, Hp. exact Hp'.
  Qed.

  Lemma zero_proj_idx τ c π c' : IsZeroCursor DD τ c → proj c π = Some c' → cur_idx c' = 0.
  Proof. intros Hz Hp. apply (zero_proj_allzero τ c π c' Hz Hp [] c'). done. Qed.

  (** A projection of [zeroCursor(τ)] is the zero cursor of the type there. *)
  Lemma zero_proj_zero τ c π τ' c' : IsZeroCursor DD τ c → TypeAt DD τ π τ' → proj c π = Some c' → IsZeroCursor DD τ' c'.
  Proof.
    intros Hz Ht Hp. destruct (IsCursor_proj _ _ _ _ (IsZeroCursor_IsCursor _ _ Hz) Ht) as (c'' & Hc'' & Hcur).
    rewrite Hp in Hc''. injection Hc'' as <-. apply (AllZero_iff_IsZeroCursor τ' c' Hcur).
    by apply (zero_proj_allzero τ c π).
  Qed.
End zero.

(** ** Resolutions, allocated positions, the write log, formation *)

Section start.
  Context {DD : Decls} {Θ : Theta}.

  (** A resolution on the fresh atom: the projection of [c] along a path
      of [τ], in [R]. *)
  Theorem start_mres_new M Lf R τ c ρ c' :
    NAtom Lf ∉ menv_names M → Θ !! R = Some τ →
    MRes DD Θ (<[MkLoc Lf (MkPos R []) := c]> M) (MkLoc Lf ρ) c' ↔
    pos_region ρ = R ∧ PathOf DD τ (pos_path ρ) ∧ proj c (pos_path ρ) = Some c'.
  Proof.
    intros HM HR. pose proof (MRes_insert_new (DD := DD) (Θ := Θ) M (MkLoc Lf (MkPos R [])) c ρ c'
      (AtomFresh_names M Lf HM)) as E. simpl in E. rewrite E. split.
    - intros (Hr & π1 & τR & τ0 & Hp & HΘ & Ht & Hpo & Hc). rewrite HR in HΘ. injection HΘ as <-.
      apply TypeAt_nil_inv in Ht as ->. rewrite Hp. done.
    - intros (Hr & Hp & Hc). split; [done|]. exists (pos_path ρ), τ, τ. split_and!; [done|done|constructor|done|done].
  Qed.

  (** The root resolves to [c] itself. *)
  Theorem start_mres_root M Lf R τ c :
    NAtom Lf ∉ menv_names M → Θ !! R = Some τ → MRes DD Θ (<[MkLoc Lf (MkPos R []) := c]> M) (MkLoc Lf (MkPos R [])) c.
  Proof. intros HM HR. apply (start_mres_new M Lf R τ c _ _ HM HR). simpl. split_and!; [done|constructor|done]. Qed.

  (** Each family member resolves, to the projection of [c] at its path, at
      index [0]: every cursor of it is at index [0], and it is the zero
      cursor of the type there. *)
  Theorem start_mres_desc M Lf R τ c π :
    NAtom Lf ∉ menv_names M → Θ !! R = Some τ → IsZeroCursor DD τ c → PathOf DD τ π →
    ∃ c', proj c π = Some c' ∧ MRes DD Θ (<[MkLoc Lf (MkPos R []) := c]> M) (MkLoc Lf (MkPos R π)) c' ∧
      cur_idx c' = 0 ∧ AllZero c' ∧ ∀ τ', TypeAt DD τ π τ' → IsZeroCursor DD τ' c'.
  Proof.
    intros HM HR Hz Hp. destruct (proj2 (proj_defined_iff _ _ π (IsZeroCursor_IsCursor _ _ Hz)) Hp) as [c' Hc'].
    exists c'. split_and!.
    - done.
    - apply (start_mres_new M Lf R τ c _ _ HM HR). by split_and!.
    - by apply (zero_proj_idx τ c π _ Hz).
    - by apply (zero_proj_allzero τ c π _ Hz).
    - intros τ' Ht. by apply (zero_proj_zero τ c π _ _ Hz).
  Qed.

  (** Every resolution on another atom is [M]'s, and every resolution of
      [M] survives. *)
  Theorem start_mres_old M Lf R c l c' :
    NAtom Lf ∉ menv_names M → loc_atom l ≠ Lf →
    MRes DD Θ (<[MkLoc Lf (MkPos R []) := c]> M) l c' ↔ MRes DD Θ M l c'.
  Proof. intros _ Hl. by apply (MRes_off (λ a, a = Lf) M); [apply MAgreeOff_insert|]. Qed.

  Theorem start_mres_keep M Lf R c l c' :
    NAtom Lf ∉ menv_names M → MRes DD Θ M l c' → MRes DD Θ (<[MkLoc Lf (MkPos R []) := c]> M) l c'.
  Proof. intros HM. apply (MRes_insert_old M (MkLoc Lf (MkPos R [])) c l c' (AtomFresh_names M Lf HM)). Qed.

  (** lem:allocpos-step, item allocstep:start: the allocated positions gain
      exactly [R]'s family. *)
  Theorem lem_allocpos_step_start M Lf R τ c ρ :
    Θ !! R = Some τ → IsZeroCursor DD τ c → NAtom Lf ∉ menv_names M →
    AllocPos DD Θ (<[MkLoc Lf (MkPos R []) := c]> M) ρ ↔
    AllocPos DD Θ M ρ ∨ (pos_region ρ = R ∧ PathOf DD τ (pos_path ρ)).
  Proof.
    intros HR Hz HM.
    rewrite (AllocPos_insert_iff M (MkLoc Lf (MkPos R [])) c τ τ ρ (AtomFresh_names M Lf HM) HR (TypeAt_nil _ _)
      (IsZeroCursor_IsCursor _ _ Hz)).
    unfold KeyCone. simpl. split; intros [H|H]; [by left| |by left|]; right.
    - destruct H as (Hr & τR & τ0 & π1 & HΘ & Ht & Hpo & Hp). rewrite HR in HΘ. injection HΘ as <-.
      apply TypeAt_nil_inv in Ht as ->. split; [done|by rewrite Hp].
    - destruct H as [Hr Hp]. split; [done|]. exists τ, τ, (pos_path ρ). split_and!; [done|constructor|done|done].
  Qed.

  (** The two parts are disjoint: awf:unstarted at [A(R) = φ] leaves [M]
      undefined at every position of [R]'s family. Only awf:unstarted is
      read, as in the source item. *)
  Theorem lem_allocpos_step_start_disjoint M (A : AEnv) R τ ρ :
    (∀ R', A !! R' = Some Unstarted → ¬ ∃ Lx π c, PathsReg DD Θ R' π ∧ MRes DD Θ M (MkLoc Lx (MkPos R' π)) c) →
    A !! R = Some Unstarted → Θ !! R = Some τ →
    AllocPos DD Θ M ρ → ¬ (pos_region ρ = R ∧ PathOf DD τ (pos_path ρ)).
  Proof.
    intros Hun HAR HR (Lx & c' & Hm) [Hr Hp]. apply (Hun R HAR). exists Lx, (pos_path ρ), c'.
    split; [by exists τ|]. destruct ρ as [R0 π]. simpl in *. by subst R0.
  Qed.

  (** The write log at the larger set. *)
  Theorem start_wlog M S Lf R c :
    NAtom Lf ∉ menv_names M → WLog (AllocPos DD Θ M) S → WLog (AllocPos DD Θ (<[MkLoc Lf (MkPos R []) := c]> M)) S.
  Proof. intros HM. exact (WLog_insert M (MkLoc Lf (MkPos R [])) c S (AtomFresh_names M Lf HM)). Qed.

  (** No event of [S] stands at a position of [R]'s family. *)
  Theorem start_no_event S M A N R τ e :
    WLog (AllocPos DD Θ M) S → AllocWF DD Θ S M A N → A !! R = Some Unstarted → Θ !! R = Some τ → e ∈ S →
    ¬ (pos_region (addr_pos e.1) = R ∧ PathOf DD τ (pos_path (addr_pos e.1))).
  Proof. intros [Hpos _] Hawf HAR HR He. apply (lem_allocpos_step_start_disjoint M A R τ); [exact (proj1 Hawf)|done..|]. by apply Hpos. Qed.

  Corollary start_unwritten S M A N R τ π i :
    WLog (AllocPos DD Θ M) S → AllocWF DD Θ S M A N → A !! R = Some Unstarted → Θ !! R = Some τ → PathOf DD τ π →
    i ∉ written_at S (MkPos R π).
  Proof.
    intros Hlog Hawf HAR HR Hp Hi. apply elem_of_written_at, elem_of_addrs in Hi as [K HK].
    by apply (start_no_event S M A N R τ (MkAddr (MkPos R π) i, K)).
  Qed.

  Corollary start_written_empty S M A N R τ π :
    WLog (AllocPos DD Θ M) S → AllocWF DD Θ S M A N → A !! R = Some Unstarted → Θ !! R = Some τ → PathOf DD τ π →
    written_at S (MkPos R π) = ∅.
  Proof. intros. apply elem_of_equiv_empty_L. intros i. by eapply start_unwritten. Qed.

  Corollary start_max_idx S M A N R τ π :
    WLog (AllocPos DD Θ M) S → AllocWF DD Θ S M A N → A !! R = Some Unstarted → Θ !! R = Some τ → PathOf DD τ π →
    max_idx S (MkPos R π) = (-1)%Z.
  Proof. intros. apply max_idx_empty_iff. by eapply start_written_empty. Qed.

  (** Formation: the new key carries a cursor of its position's type, on an
      atom no key of [M] carries. *)
  Theorem start_mwf M Lf R τ c :
    MWF DD Θ M → Θ !! R = Some τ → IsZeroCursor DD τ c → NAtom Lf ∉ menv_names M →
    MWF DD Θ (<[MkLoc Lf (MkPos R []) := c]> M).
  Proof.
    intros Hwf HR Hz HM.
    exact (MWF_extend M Lf R [] c τ τ Hwf (AtomFresh_names M Lf HM) HR (TypeAt_nil _ _) (IsZeroCursor_IsCursor _ _ Hz)).
  Qed.
End start.

(** ** A constraint environment extended by [start] entries only *)

(** [C'] keeps [C]'s entries and adds only entries naming no source:
    predecessors, position chains, sources, field links and chain roots are
    [C]'s. *)
Section cstart.
  Context (C C' : CEnv) (Hold : ∀ l le, C !! l = Some le → C' !! l = Some le)
    (Hnew : ∀ l le, C' !! l = Some le → C !! l = Some le ∨ le_source le = None).

  Lemma cstart_lookup l le : le_source le ≠ None → C' !! l = Some le ↔ C !! l = Some le.
  Proof. intros Hs. split; [|apply Hold]. intros H. by destruct (Hnew l le H). Qed.

  Lemma Pred_cstart a b : Pred C' a b ↔ Pred C a b.
  Proof.
    unfold Pred. split; intros [Hp H]; (split; [done|]);
      (destruct H as [(K & H)|[(τ' & H)|(K & k & t & H)]];
        [left; exists K|right; left; exists τ'|right; right; exists K, k, t]);
      first [apply (cstart_lookup b); (discriminate || done) | by apply Hold].
  Qed.

  Lemma FieldPred_cstart a b : FieldPred C' a b ↔ FieldPred C a b.
  Proof.
    unfold FieldPred. split; intros [Hp (K & k & t & H)]; (split; [done|]); exists K, k, t;
      first [apply (cstart_lookup b); (discriminate || done) | by apply Hold].
  Qed.

  Lemma PosChain_cstart ρ ls : PosChain C' ρ ls ↔ PosChain C ρ ls.
  Proof. unfold PosChain. by setoid_rewrite Pred_cstart. Qed.

  Lemma FieldPosChain_cstart ρ ls : FieldPosChain C' ρ ls ↔ FieldPosChain C ρ ls.
  Proof. unfold FieldPosChain. rewrite PosChain_cstart. by setoid_rewrite FieldPred_cstart. Qed.

  Lemma FieldJoined_cstart ρ x y : FieldJoined C' ρ x y ↔ FieldJoined C ρ x y.
  Proof. unfold FieldJoined. by setoid_rewrite FieldPosChain_cstart. Qed.

  Lemma InSources_cstart l : InSources C' l ↔ InSources C l.
  Proof.
    split; intros (l1 & le & H & Hs); exists l1, le; (split; [|done]).
    - apply (cstart_lookup l1 le); [by rewrite Hs|done].
    - by apply Hold.
  Qed.

  Lemma InFieldLinks_cstart l : InFieldLinks C' l ↔ InFieldLinks C l.
  Proof.
    split; intros (l' & K & j & t & H); exists l', K, j, t.
    - apply (cstart_lookup l); [discriminate|done].
    - by apply Hold.
  Qed.

  Lemma ChainRoot_cstart l r : ChainRoot C' l r ↔ ChainRoot C l r.
  Proof.
    split; induction 1 as [l Hn|l l' K k t r Hl Hp _ IH].
    - apply CR_base. by rewrite <-InFieldLinks_cstart.
    - apply (CR_step _ l l' K k t r); [|done|done]. apply (cstart_lookup l); [discriminate|done].
    - apply CR_base. by rewrite InFieldLinks_cstart.
    - apply (CR_step _ l l' K k t r); [by apply Hold|done|done].
  Qed.
End cstart.

(** ** The fourteen clauses *)

Section clauses.
  Context {DD : Decls} {Θ : Theta}.
  Context (Σ : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (M : MEnv) (S : Store)
    (Lf : Atom) (R : Region) (τ : Ty) (c : cursor) (N' : LocSet).
  Context (HR : Θ !! R = Some τ) (Hc : IsZeroCursor DD τ c) (HM : NAtom Lf ∉ menv_names M)
    (HAR : A !! R = Some Unstarted)
    (HN' : ∀ x, x ∈ N' ↔ x ∈ N ∨ ∃ π, PathsReg DD Θ R π ∧ x = MkLoc Lf (MkPos R π))
    (Hawf : AllocWF DD Θ S M A N) (Hnur : Nursery DD Θ S M N) (Hlog : WLog (AllocPos DD Θ M) S)
    (HΣ : NAtom Lf ∉ locset_names Σ) (HC : NAtom Lf ∉ cenv_names C) (HA : ¬ AEnvOcc A (NAtom Lf))
    (HN : NAtom Lf ∉ locset_names N) (HU : NAtom Lf ∉ locset_names U).

  Local Notation M' := (<[MkLoc Lf (MkPos R []) := c]> M).
  Local Notation C' := (<[MkLoc Lf (MkPos R []) := LStart R τ]> C).
  Local Notation A' := (<[R := Started (fam_const DD τ Lf)]> A).

  (** *** Readings at the new state *)

  Lemma ss_agree : MAgreeOff (λ a, a = Lf) M M'.
  Proof. by apply MAgreeOff_insert. Qed.

  Lemma ss_old l : loc_atom l ≠ Lf → ∀ c', MRes DD Θ M' l c' ↔ MRes DD Θ M l c'.
  Proof. exact (MRes_off _ _ _ ss_agree l). Qed.

  Lemma ss_new_loc l c' : loc_atom l = Lf →
    MRes DD Θ M' l c' ↔ pos_region (loc_pos l) = R ∧ PathOf DD τ (pos_path (loc_pos l)) ∧ proj c (pos_path (loc_pos l)) = Some c'.
  Proof. destruct l as [La ρ]. simpl. intros ->. by apply start_mres_new. Qed.

  Lemma ss_paths π : PathsReg DD Θ R π ↔ PathOf DD τ π.
  Proof. split; [intros (τR & HΘ & Hp); rewrite HR in HΘ; by injection HΘ as <-|intros Hp; by exists τ]. Qed.

  Lemma ss_mres_ex π : PathOf DD τ π → ∃ c', proj c π = Some c' ∧ MRes DD Θ M' (MkLoc Lf (MkPos R π)) c'.
  Proof. intros Hp. destruct (start_mres_desc M Lf R τ c π HM HR Hc Hp) as (c' & H1 & H2 & _). by exists c'. Qed.

  Lemma ss_zero π c' : proj c π = Some c' → cur_idx c' = 0.
  Proof. exact (zero_proj_idx τ c π c' Hc). Qed.

  Lemma ss_none_loc l c' : pos_region (loc_pos l) = R → PathOf DD τ (pos_path (loc_pos l)) → ¬ MRes DD Θ M l c'.
  Proof.
    destruct l as [La [R0 π]]. simpl. intros -> Hp. apply (AllocWF_unstarted S M A N R Hawf HAR La π c').
    by apply ss_paths.
  Qed.

  (** At a position of the family, only the fresh atom resolves. *)
  Lemma ss_family_atom l c' :
    pos_region (loc_pos l) = R → PathOf DD τ (pos_path (loc_pos l)) → MRes DD Θ M' l c' → loc_atom l = Lf.
  Proof.
    intros Hr Hp Hm. destruct (decide (loc_atom l = Lf)) as [|Hne]; [done|]. exfalso.
    apply (ss_none_loc l c' Hr Hp). by apply (ss_old l Hne).
  Qed.

  Lemma ss_unwritten π i : PathOf DD τ π → i ∉ written_at S (MkPos R π).
  Proof. intros Hp. exact (start_unwritten S M A N R τ π i Hlog Hawf HAR HR Hp). Qed.

  Lemma ss_Σ l : l ∈ Σ → loc_atom l ≠ Lf.
  Proof. by apply locset_fresh_atom. Qed.
  Lemma ss_N l : l ∈ N → loc_atom l ≠ Lf.
  Proof. by apply locset_fresh_atom. Qed.
  Lemma ss_U l : l ∈ U → loc_atom l ≠ Lf.
  Proof. by apply locset_fresh_atom. Qed.
  Lemma ss_ckey l le : C !! l = Some le → loc_atom l ≠ Lf.
  Proof. by apply cenv_fresh_key. Qed.
  Lemma ss_csrc l le l' : C !! l = Some le → le_source le = Some l' → loc_atom l' ≠ Lf.
  Proof. by apply cenv_fresh_source. Qed.
  Lemma ss_obs R' π E : Observe DD Θ A R' π (OLoc E) → loc_atom E ≠ Lf.
  Proof. by apply aenv_fresh_observe. Qed.

  Lemma ss_N'_old x : loc_atom x ≠ Lf → x ∈ N' ↔ x ∈ N.
  Proof. intros Hx. rewrite HN'. split; [intros [?|(π & _ & ->)]; done|by left]. Qed.

  Lemma ss_N'_loc l : loc_atom l = Lf → l ∈ N' ↔ pos_region (loc_pos l) = R ∧ PathOf DD τ (pos_path (loc_pos l)).
  Proof.
    intros Hl. rewrite HN'. split.
    - intros [Hx|(π & Hp & ->)]; [exfalso; by apply (ss_N l Hx)|]. simpl. split; [done|]. by apply ss_paths.
    - intros [Hr Hp]. right. exists (pos_path (loc_pos l)). split; [by apply ss_paths|].
      destruct l as [La [R0 π]]. simpl in *. by subst.
  Qed.

  Lemma ss_N'_sub x : x ∈ N → x ∈ N'.
  Proof. intros. apply HN'. by left. Qed.

  Lemma ss_obs_cases R' π E : Observe DD Θ A' R' π (OLoc E) →
    (R' = R ∧ PathOf DD τ π ∧ E = MkLoc Lf (MkPos R π)) ∨ (R' ≠ R ∧ Observe DD Θ A R' π (OLoc E)).
  Proof.
    intros (τR & HΘ & Hp & [[_ ?]|(f & L & Hf & HL & [= ->])]); [discriminate|].
    destruct (decide (R' = R)) as [->|Hne].
    - left. rewrite lookup_insert in Hf. injection Hf as <-. rewrite HR in HΘ. injection HΘ as <-.
      unfold fam_const in HL. cbv beta in HL. case_decide; [|done]. injection HL as <-. done.
    - right. rewrite lookup_insert_ne in Hf by exact (not_eq_sym Hne). split; [done|]. exists τR. split_and!; [done|done|].
      right. by exists f, L.
  Qed.

  Lemma ss_obs_new π : PathOf DD τ π → Observe DD Θ A' R π (OLoc (MkLoc Lf (MkPos R π))).
  Proof.
    intros Hp. exists τ. split_and!; [done|done|]. right. exists (fam_const DD τ Lf), Lf.
    rewrite lookup_insert. split_and!; [done| |done]. unfold fam_const. by case_decide.
  Qed.

  Lemma ss_C_none : C !! MkLoc Lf (MkPos R []) = None.
  Proof. by apply (cenv_fresh_lookup C Lf). Qed.

  Lemma ss_C_old l le : C !! l = Some le → C' !! l = Some le.
  Proof. intros Hl. rewrite lookup_insert_ne; [done|]. intros <-. by rewrite ss_C_none in Hl. Qed.

  Lemma ss_C_new l le : C' !! l = Some le → C !! l = Some le ∨ le_source le = None.
  Proof. intros [[<- <-]|[_ Hl]]%lookup_insert_Some; [by right|by left]. Qed.

  Lemma ss_same_loc (x y : Loc) : loc_atom x = loc_atom y → loc_pos x = loc_pos y → x = y.
  Proof. destruct x, y. simpl. by intros -> ->. Qed.

  (** Two resolved members at one position: both on [L_f], or neither. *)
  Lemma ss_pair_atoms x y cx cy : loc_pos x = loc_pos y → MRes DD Θ M' x cx → MRes DD Θ M' y cy →
    (loc_atom x = Lf ∧ loc_atom y = Lf) ∨ (loc_atom x ≠ Lf ∧ loc_atom y ≠ Lf).
  Proof.
    intros Hp Hx Hy. destruct (decide (loc_atom x = Lf)) as [Hx'|Hx'];
      destruct (decide (loc_atom y = Lf)) as [Hy'|Hy']; [by left| | |by right]; exfalso.
    - apply (ss_new_loc x cx Hx') in Hx as (Hr & Hpo & _). apply Hy'.
      apply (ss_family_atom y cy); [by rewrite <-Hp|by rewrite <-Hp|done].
    - apply (ss_new_loc y cy Hy') in Hy as (Hr & Hpo & _). apply Hx'.
      apply (ss_family_atom x cx); [by rewrite Hp|by rewrite Hp|done].
  Qed.

  (** *** The clauses *)

  (** swf:complete, at [Σ] (no member on [L_f]). *)
  Lemma start_complete : Complete DD Θ S M Σ → Complete DD Θ S M' Σ.
  Proof.
    intros H l Hl. destruct (H l Hl) as (c' & Hm & Hrest). exists c'. split; [|done].
    by rewrite (ss_old l (ss_Σ l Hl)).
  Qed.

  (** swf:constraints: the new [start] entry is realized by [c], all zero;
      every old entry as before. *)
  Lemma start_creal : CReal DD Θ S C M → CReal DD Θ S C' M'.
  Proof.
    intros H l le Hl. apply lookup_insert_Some in Hl as [[<- <-]|[_ Hl]].
    - apply Realizes_Start_iff. split; [|reflexivity]. exists c. split; [by apply (start_mres_root M Lf R τ c)|].
      intros π c' Hp. by apply (ss_zero π c').
    - rewrite (Realizes_off (λ a, a = Lf) M M' ss_agree S l le (ss_ckey l le Hl) (λ l' Hs, ss_csrc l le l' Hl Hs)).
      by apply H.
  Qed.

  (** def:allocwf: awf:unstarted loses its instance at [R] and gains none;
      awf:entry at the family reaches only awf:above-mark, [0 > -1]. *)
  Lemma start_allocwf : AllocWF DD Θ S M' A' N'.
  Proof.
    split.
    - intros R' HR' (Lx & π & c' & Hp & Hm). destruct (decide (R' = R)) as [->|Hne].
      + by rewrite lookup_insert in HR'.
      + rewrite lookup_insert_ne in HR' by exact (not_eq_sym Hne). destruct (decide (Lx = Lf)) as [->|HL].
        * apply (ss_new_loc (MkLoc Lf _) c' eq_refl) in Hm as (Hr & _). simpl in Hr. exact (Hne Hr).
        * apply (proj1 Hawf R' HR'). exists Lx, π, c'. split; [done|]. by rewrite <-(ss_old (MkLoc Lx (MkPos R' π)) HL).
    - intros R' π E Ho. destruct (ss_obs_cases R' π E Ho) as [(-> & Hp & ->)|(Hne & Ho')].
      + destruct (ss_mres_ex π Hp) as (c' & Hc' & Hm). destruct (PathOf_TypeAt _ _ Hp) as [τ' Ht].
        exists c', τ'. split_and!; [done|by exists τ| |].
        * intros Hn. exfalso. apply Hn. by apply (ss_N'_loc (MkLoc Lf _) eq_refl).
        * intros _. unfold EntryPending.
          rewrite (start_max_idx S M A N R τ π Hlog Hawf HAR HR Hp), (ss_zero π c' Hc'). lia.
      + destruct (proj2 Hawf R' π E Ho') as (c' & τ' & Hm & Ht & Hw & Hpd). pose proof (ss_obs R' π E Ho') as HE.
        exists c', τ'. rewrite (ss_old E HE). split_and!; [done|done| |].
        * intros Hn. apply Hw. intros Hn'. apply Hn. by apply ss_N'_sub.
        * intros Hn. apply Hpd. by apply (ss_N'_old E HE).
  Qed.

  (** swf:nursery: each new member resolves at index [0], an unwritten
      cell. *)
  Lemma start_nursery : Nursery DD Θ S M' N'.
  Proof.
    intros l Hl. destruct (decide (loc_atom l = Lf)) as [HL|HL].
    - apply (ss_N'_loc l HL) in Hl as [Hr Hp]. destruct l as [La [R0 π]]. simpl in HL, Hr, Hp. subst La R0.
      destruct (ss_mres_ex π Hp) as (c' & Hc' & Hm). exists c'. split; [done|]. rewrite (ss_zero π c' Hc').
      by apply ss_unwritten.
    - apply (ss_N'_old l HL) in Hl. destruct (Hnur l Hl) as (c' & Hm & Hw). exists c'. by rewrite (ss_old l HL).
  Qed.

  (** swf:claims-walk, at [U]. *)
  Lemma start_walk : ClaimsWalk DD Θ S M U → ClaimsWalk DD Θ S M' U.
  Proof.
    intros H l Hl. destruct (H l Hl) as (c' & Hm & Hrest). exists c'. split; [|done].
    by rewrite (ss_old l (ss_U l Hl)).
  Qed.

  (** swf:claims-cover: a written cell's position is allocated by [M] (the
      write log), so the old witness applies. *)
  Lemma start_cover : ClaimsCover DD Θ S M U → ClaimsCover DD Θ S M' U.
  Proof.
    intros H ρ i _ Hi. assert (Hp : AllocPos DD Θ M ρ).
    { pose proof Hi as Hi'. apply elem_of_written_at, elem_of_addrs in Hi' as [K HK]. exact (proj1 Hlog _ HK). }
    destruct (H ρ i Hp Hi) as (lu & π' & τ' & c' & ce & k1 & k2 & Hu & Ht & Hpth & Hρ & Hm & He & H1 & H2 & Hk).
    pose proof (ss_U lu Hu) as HL. exists lu, π', τ', c', ce, k1, k2.
    rewrite (ss_old lu HL), (EndOf_off _ _ _ ss_agree S lu HL). split_and!; try done; lia.
  Qed.

  (** swf:claims-disjoint: the same read sets. *)
  Lemma start_disjoint : ClaimsDisjoint DD Θ S M U → ClaimsDisjoint DD Θ S M' U.
  Proof.
    intros H l1 l2 X1 X2 H1 H2 Hne Hr1 Hr2.
    rewrite (MemberReads_off _ _ _ ss_agree S l1 (ss_U l1 H1)) in Hr1.
    rewrite (MemberReads_off _ _ _ ss_agree S l2 (ss_U l2 H2)) in Hr2.
    by apply (H l1 l2).
  Qed.

  (** swf:chains, first conjunct: at the family one member per position,
      joined by the length-zero chain. *)
  Lemma start_roots : ChainsRoots DD Θ C M N → ChainsRoots DD Θ C' M' N'.
  Proof.
    intros H x y cx cy Hx Hy Hp Hmx Hmy.
    destruct (ss_pair_atoms x y cx cy Hp Hmx Hmy) as [[Hax Hay]|[Hax Hay]].
    - assert (Hxy : x = y) by (apply ss_same_loc; [by rewrite Hax, Hay|done]). subst y.
      apply (ss_new_loc x cx Hax) in Hmx as (_ & _ & Hcx). apply (ss_new_loc x cy Hax) in Hmy as (_ & _ & Hcy).
      rewrite Hcx in Hcy. injection Hcy as <-. split; [intros _; by apply FieldJoined_refl|done].
    - rewrite (ss_old x Hax) in Hmx. rewrite (ss_old y Hay) in Hmy.
      rewrite (FieldJoined_cstart C C' ss_C_old ss_C_new).
      apply (H x y cx cy); [by apply (ss_N'_old x Hax)|by apply (ss_N'_old y Hay)|done|done|done].
  Qed.

  (** swf:chains, second conjunct: the new entry names no source. *)
  Lemma start_uses : ChainsUses C N → ChainsUses C' N'.
  Proof.
    intros H x l1 l2 le1 le2 Hx H1 H2 Hs1 Hs2.
    assert (H1' : C !! l1 = Some le1) by (destruct (ss_C_new l1 le1 H1) as [|E]; [done|by rewrite Hs1 in E]).
    assert (H2' : C !! l2 = Some le2) by (destruct (ss_C_new l2 le2 H2) as [|E]; [done|by rewrite Hs2 in E]).
    apply (H x l1 l2 le1 le2); try done. by apply (ss_N'_old x (ss_csrc l1 le1 x H1' Hs1)).
  Qed.

  (** swf:chains, third conjunct: no source is on [L_f]. *)
  Lemma start_entry : ChainsEntry DD Θ C A N → ChainsEntry DD Θ C' A' N'.
  Proof.
    intros H R' π E Ho HE Hsrc. apply (InSources_cstart C C' ss_C_old ss_C_new) in Hsrc.
    assert (HEa : loc_atom E ≠ Lf) by (destruct Hsrc as (l1 & le & Hl1 & Hs); by apply (ss_csrc l1 le E)).
    destruct (ss_obs_cases R' π E Ho) as [(_ & _ & ->)|(_ & Ho')]; [done|].
    apply (H R' π E Ho'); [by apply (ss_N'_old E HEa)|done].
  Qed.

  Lemma start_chains : Chains DD Θ C A M N → Chains DD Θ C' A' M' N'.
  Proof. intros (H1 & H2 & H3). split_and!; [by apply start_roots|by apply start_uses|by apply start_entry]. Qed.

  (** swf:entry-max: at the family the member is the entry. *)
  Lemma start_entrymax : EntryMax DD Θ A M N → EntryMax DD Θ A' M' N'.
  Proof.
    intros H R' π E x cx cE Ho Hx Hp Hmx HmE.
    destruct (ss_obs_cases R' π E Ho) as [(-> & Hpo & ->)|(Hne & Ho')].
    - assert (Hax : loc_atom x = Lf) by (apply (ss_family_atom x cx); [by rewrite Hp|by rewrite Hp|done]).
      assert (Hxe : x = MkLoc Lf (MkPos R π)) by (destruct x as [La ρ]; simpl in Hax, Hp; by subst La ρ). subst x.
      apply (ss_new_loc (MkLoc Lf _) cx eq_refl) in Hmx as (_ & _ & H1). apply (ss_new_loc (MkLoc Lf _) cE eq_refl) in HmE as (_ & _ & H2).
      rewrite H1 in H2. injection H2 as ->. lia.
    - pose proof (ss_obs R' π E Ho') as HEa.
      assert (Hax : loc_atom x ≠ Lf).
      { intros Hax. apply (ss_new_loc x cx Hax) in Hmx as (Hr & _). rewrite Hp in Hr. simpl in Hr. exact (Hne Hr). }
      rewrite (ss_old x Hax) in Hmx. rewrite (ss_old E HEa) in HmE.
      apply (H R' π E x cx cE Ho'); [by apply (ss_N'_old x Hax)|done|done|done].
  Qed.

  (** swf:node-order, at [U]. *)
  Lemma start_nodeorder : NodeOrder DD Θ S M U → NodeOrder DD Θ S M' U.
  Proof.
    intros H lu c' τ' c'' t t' Hu Hm. rewrite (ss_old lu (ss_U lu Hu)) in Hm. exact (H lu c' τ' c'' t t' Hu Hm).
  Qed.

  (** swf:cursor-cut: at the family no cell is written. *)
  Lemma start_cut : CursorCut DD Θ S M N U → CursorCut DD Θ S M' N' U.
  Proof.
    intros H lx cb τ' π1 π3 k1 k2 i1 i2 Hx Hb Ht Hp1 Hp3 Hk1 Hk2 Hi1 Hlt1 Hi2 Hle2.
    destruct (decide (loc_atom lx = Lf)) as [HL|HL].
    - exfalso. destruct Hb as [[_ Hm]|[Hu _]]; [|by apply (ss_U lx Hu)].
      apply (ss_new_loc lx cb HL) in Hm as (Hr & Hpo & _).
      destruct Ht as (τR & HΘ & Ht). rewrite Hr, HR in HΘ. injection HΘ as <-.
      apply (ss_unwritten (pos_path (loc_pos lx) ++ π1) i1); [by apply (PathOf_app _ _ τ')|].
      unfold Below, pos_extend in Hi1. by rewrite Hr in Hi1.
    - assert (Hx' : lx ∈ N ∪ U).
      { apply elem_of_union in Hx as [Hx|Hx]; apply elem_of_union; [left; by apply (ss_N'_old lx HL)|by right]. }
      rewrite (MemBoundary_off _ _ _ ss_agree S N N' U U lx cb HL (ss_N'_old lx HL) (iff_refl _)) in Hb.
      exact (H lx cb τ' π1 π3 k1 k2 i1 i2 Hx' Hb Ht Hp1 Hp3 Hk1 Hk2 Hi1 Hlt1 Hi2 Hle2).
  Qed.

  (** swf:straddler: at the family the only pending member is the entry,
      its own chain root (no field link is on [L_f]). *)
  Lemma start_straddler : Straddler DD Θ C A N → Straddler DD Θ C' A' N'.
  Proof.
    intros H R' π E x Ho Hx Hp Hs. rewrite (ChainRoot_cstart C C' ss_C_old ss_C_new).
    destruct (ss_obs_cases R' π E Ho) as [(-> & Hpo & ->)|(Hne & Ho')].
    - assert (Hax : loc_atom x = Lf).
      { destruct (decide (loc_atom x = Lf)) as [|HL]; [done|]. exfalso.
        apply (ss_N'_old x HL) in Hx. destruct (Hnur x Hx) as (cx & Hm & _).
        apply (ss_none_loc x cx); [by rewrite Hp|by rewrite Hp|done]. }
      assert (Hxe : x = MkLoc Lf (MkPos R π)) by (destruct x as [La ρ]; simpl in Hax, Hp; by subst La ρ). subst x.
      apply CR_base. intros (l' & K & j & t & Hl). by apply (ss_ckey _ _ Hl).
    - assert (Hax : loc_atom x ≠ Lf).
      { intros Hax. apply (ss_N'_loc x Hax) in Hx as [Hr _]. rewrite Hp in Hr. simpl in Hr. exact (Hne Hr). }
      apply (H R' π E x Ho'); [by apply (ss_N'_old x Hax)|done|].
      destruct Hs as (π' & τ' & Hne' & Ht & Hpo & Hm). exists π', τ'. split_and!; [done|done|done|].
      by apply (ss_N'_old (MkLoc (loc_atom x) (Below (MkPos R' π) π')) Hax).
  Qed.

  (** swf:member-front, universal: at the family the member is the pending
      entry, whose boundary and frontier are both the projection of [c];
      elsewhere the boundary and the frontier are [M]'s. *)
  Lemma start_memberfront : MemberFront DD Θ S A M N U → MemberFront DD Θ S A' M' N' U.
  Proof.
    intros H R' π E lx Ho Hx Hp Hd.
    destruct (ss_obs_cases R' π E Ho) as [(-> & Hpo & ->)|(Hne & Ho')].
    - destruct Hd as [cx Hm].
      assert (Hax : loc_atom lx = Lf) by (apply (ss_family_atom lx cx); [by rewrite Hp|by rewrite Hp|done]).
      assert (Hxe : lx = MkLoc Lf (MkPos R π)) by (destruct lx as [La ρ]; simpl in Hax, Hp; by subst La ρ). subst lx.
      assert (HE : MkLoc Lf (MkPos R π) ∈ N') by (by apply (ss_N'_loc (MkLoc Lf _) eq_refl)).
      assert (HEU : MkLoc Lf (MkPos R π) ∉ U) by (intros Hu; by apply (ss_U _ Hu)).
      destruct (ss_mres_ex π Hpo) as (cp & Hcp & Hmp).
      assert (Hb : ∀ cb, MemBoundary DD Θ S M' N' U (MkLoc Lf (MkPos R π)) cb → cb = cp).
      { intros cb [[_ Hm']|[Hu _]]; [|done]. apply (ss_new_loc (MkLoc Lf _) cb eq_refl) in Hm' as (_ & _ & Hc').
        simpl in Hc'. rewrite Hcp in Hc'. by injection Hc' as ->. }
      assert (Hf : ∀ cf, Front DD Θ S M' N' (MkLoc Lf (MkPos R π)) cf → cf = cp).
      { intros cf (c0 & Hm0 & [[Hn _]|[_ ->]]); [done|]. apply (ss_new_loc (MkLoc Lf _) c0 eq_refl) in Hm0 as (_ & _ & Hc').
        simpl in Hc'. rewrite Hcp in Hc'. by injection Hc' as ->. }
      split.
      + exists cp, cp. split; [by left|]. by apply Front_pending.
      + intros cb cf τ' π' Hb' Hf' Ht Hp'. rewrite (Hb cb Hb'), (Hf cf Hf').
        destruct Ht as (τR & HΘ & Ht). simpl in HΘ, Ht. rewrite HR in HΘ. injection HΘ as <-.
        destruct (IsCursor_proj _ _ _ _ (IsZeroCursor_IsCursor _ _ Hc) Ht) as (cp' & Hcp' & Hcur).
        rewrite Hcp in Hcp'. injection Hcp' as <-.
        destruct (proj2 (proj_defined_iff _ _ π' Hcur) Hp') as [d Hd].
        exists (cur_idx d), (cur_idx d). unfold root_at. rewrite Hd. split_and!; [done|done|lia].
    - pose proof (ss_obs R' π E Ho') as HEa.
      assert (Hax : loc_atom lx ≠ Lf).
      { intros Hax. apply elem_of_union in Hx as [Hx|Hx]; [|by apply (ss_U lx Hx)].
        apply (ss_N'_loc lx Hax) in Hx as [Hr _]. rewrite Hp in Hr. simpl in Hr. exact (Hne Hr). }
      assert (Hx' : lx ∈ N ∪ U).
      { apply elem_of_union in Hx as [Hx|Hx]; apply elem_of_union; [left; by apply (ss_N'_old lx Hax)|by right]. }
      assert (EB : ∀ cb, MemBoundary DD Θ S M' N' U lx cb ↔ MemBoundary DD Θ S M N U lx cb).
      { intros cb. exact (MemBoundary_off _ _ _ ss_agree S N N' U U lx cb Hax (ss_N'_old lx Hax) (iff_refl _)). }
      assert (EF : ∀ cf, Front DD Θ S M' N' E cf ↔ Front DD Θ S M N E cf).
      { intros cf. exact (Front_off _ _ _ ss_agree S N N' E cf HEa (ss_N'_old E HEa)). }
      rewrite (MDef_off _ _ _ ss_agree lx Hax) in Hd.
      destruct (H R' π E lx Ho' Hx' Hp Hd) as [(cb & cf & Hb & Hf) H2]. split.
      + exists cb, cf. by rewrite EB, EF.
      + intros cb' cf' τ' π' Hb' Hf'. rewrite EB in Hb'. rewrite EF in Hf'. exact (H2 cb' cf' τ' π' Hb' Hf').
  Qed.

  (** swf:nursery-cross: at the family the antecedent's strict inequality
      compares two readings of one cursor. *)
  Lemma start_cross : NurseryCross DD Θ M N → NurseryCross DD Θ M' N'.
  Proof.
    intros H x y cx cy τ' π1 π3 kx1 ky1 kx2 ky2 Hx Hy Hp Hmx Hmy Ht Hp1 Hp3 H1 H2 H3 H4 Hlt.
    destruct (ss_pair_atoms x y cx cy Hp Hmx Hmy) as [[Hax Hay]|[Hax Hay]].
    - exfalso. assert (Hxy : x = y) by (apply ss_same_loc; [by rewrite Hax, Hay|done]). subst y.
      apply (ss_new_loc x cx Hax) in Hmx as (_ & _ & Hcx). apply (ss_new_loc x cy Hax) in Hmy as (_ & _ & Hcy).
      rewrite Hcx in Hcy. injection Hcy as <-. rewrite H1 in H2. injection H2 as <-. lia.
    - rewrite (ss_old x Hax) in Hmx. rewrite (ss_old y Hay) in Hmy.
      apply (H x y cx cy τ' π1 π3 kx1 ky1 kx2 ky2); try done; [by apply (ss_N'_old x Hax)|by apply (ss_N'_old y Hay)].
  Qed.
End clauses.

(** ** lem:preservation-ls, the store paragraphs *)

(** def:storewf at the post-state of D-LetLoc-Start. *)
Theorem storewf_start {DD : Decls} {Θ : Theta} Σ C A N U M S Lf R τ c N' :
  WLog (AllocPos DD Θ M) S → StoreWF DD Θ Σ C A N U M S →
  A !! R = Some Unstarted → Θ !! R = Some τ → IsZeroCursor DD τ c →
  NAtom Lf ∉ menv_names M → NAtom Lf ∉ locset_names Σ → NAtom Lf ∉ cenv_names C →
  ¬ AEnvOcc A (NAtom Lf) → NAtom Lf ∉ locset_names N → NAtom Lf ∉ locset_names U →
  (∀ x, x ∈ N' ↔ x ∈ N ∨ ∃ π, PathsReg DD Θ R π ∧ x = MkLoc Lf (MkPos R π)) →
  StoreWF DD Θ Σ (<[MkLoc Lf (MkPos R []) := LStart R τ]> C)
    (<[R := Started (fam_const DD τ Lf)]> A) N' U (<[MkLoc Lf (MkPos R []) := c]> M) S.
Proof.
  intros Hlog (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14)
    HAR HR Hc HM HΣ HC HA HN HU HN'.
  unfold StoreWF. split_and!.
  - eapply start_complete; eassumption.
  - eapply start_creal; eassumption.
  - eapply start_allocwf; eassumption.
  - eapply start_nursery; eassumption.
  - eapply start_walk; eassumption.
  - eapply start_cover; eassumption.
  - eapply start_disjoint; eassumption.
  - eapply start_chains; eassumption.
  - eapply start_entrymax; eassumption.
  - eapply start_nodeorder; eassumption.
  - eapply start_cut; eassumption.
  - eapply start_straddler; eassumption.
  - eapply start_memberfront; eassumption.
  - eapply start_cross; eassumption.
Qed.
