(** * lem:sigma-split, items ss:wf and ss:inj: the algebra

    The factorization [σ = σ_par ∘ σ_out] and [σ_out]'s injectivity, read
    off hypotheses on [σ] alone ([Section split]); the call's own data
    supply them in [SoCal.Results.CallCensus].

    - [σ_par] is a relocation ([par_relocation]). Its two branches do not
      overlap: the output region [R'] is no domain region of [σ]
      ([HR'nd]).
    - The factorization holds at every location and position not at [R']
      ([comp_loc_off], [comp_pos_off]), so at every domain region of [σ]
      ([comp_loc], [comp_pos]) and at every region all three fix, the
      local regions a freshened body binds among them ([local_fixed]).
      It carries to terms, located types, variable environments and
      location sets whose locations so stand ([comp_expr], [comp_lty],
      [comp_tenv], [comp_locset]).
    - It fails at [R'] itself, at a location whose atom [a_R] moves
      ([comp_fails_at_out]): [σ] fixes such a location and [σ_par]
      rewrites its atom.
    - [σ_out] is injective on the locations whose atom is not the output
      atom (unless that is [L]) and whose region is not the output region,
      and on the positions not at the output region ([sout_inj],
      [sout_pos_inj], from [lsl_inj] and [sp_inj] of
      [SoCal.Results.LocAction]).

    Nothing assumes distinct formal regions to have distinct actual
    regions, the actual locations to be distinct, or the target prefixes
    to be disjoint; [σ] and [σ_par] are not claimed injective. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Syntax Names Envs Subst Results.Subst Results.Rename Prepare Results.Prepare
  LocAction Results.LocAction CallSplit.

(** ** The location map on terms *)

Lemma lm_val_ls σ v : ls_val σ v = lm_val (ls_loc σ) v.
Proof. by destruct v. Qed.

Lemma lm_le_ls σ le : ls_le σ le = lm_le (ls_loc σ) le.
Proof. by destruct le. Qed.

Lemma lm_expr_ls σ : (∀ e, ls_expr σ e = lm_expr (ls_loc σ) e) ∧ (∀ p, ls_pat σ p = lm_pat (ls_loc σ) p).
Proof.
  apply (Expr_mutind (λ e, ls_expr σ e = lm_expr (ls_loc σ) e) (λ p, ls_pat σ p = lm_pat (ls_loc σ) p));
    cbn [ls_expr ls_pat lm_expr lm_pat].
  - intros v. by rewrite lm_val_ls.
  - intros f locs args. f_equal; try (apply list_fmap_ext; intros _ v _; apply lm_val_ls).
  - intros K l args. f_equal; try (apply list_fmap_ext; intros _ v _; apply lm_val_ls).
  - intros x t e1 e2 -> ->; done.
  - intros l le e ->; by rewrite lm_le_ls.
  - intros R τ e ->; done.
  - intros v pats IH. rewrite lm_val_ls. f_equal. by apply map_ext_Forall.
  - intros K bs e ->; done.
Qed.

Section lm_laws.
  Context (f g : Loc → Loc).

  Lemma lm_val_comp v : lm_val f (lm_val g v) = lm_val (λ l, f (g l)) v.
  Proof. by destruct v. Qed.

  Lemma lm_le_comp le : lm_le f (lm_le g le) = lm_le (λ l, f (g l)) le.
  Proof. by destruct le. Qed.

  Lemma lm_expr_comp : (∀ e, lm_expr f (lm_expr g e) = lm_expr (λ l, f (g l)) e) ∧
                       (∀ p, lm_pat f (lm_pat g p) = lm_pat (λ l, f (g l)) p).
  Proof.
    apply (Expr_mutind (λ e, lm_expr f (lm_expr g e) = lm_expr (λ l, f (g l)) e)
      (λ p, lm_pat f (lm_pat g p) = lm_pat (λ l, f (g l)) p)); cbn [lm_expr lm_pat].
    - intros v. by rewrite lm_val_comp.
    - intros h locs args. f_equal; rewrite <-list_fmap_compose; [done|]. apply list_fmap_ext. intros _ v _. apply lm_val_comp.
    - intros K l args. f_equal. rewrite <-list_fmap_compose. apply list_fmap_ext. intros _ v _. apply lm_val_comp.
    - intros x t e1 e2 -> ->; done.
    - intros l le e ->; by rewrite lm_le_comp.
    - intros R τ e ->; done.
    - intros v pats IH. rewrite lm_val_comp, map_map. f_equal. by apply map_ext_Forall.
    - intros K bs e ->; f_equal; rewrite <-list_fmap_compose; done.
  Qed.

  Lemma lm_val_congr v : (∀ l, l ∈ val_locs v → f l = g l) → lm_val f v = lm_val g v.
  Proof. destruct v as [x|l]; simpl; [done|]. intros H. f_equal. apply H. by left. Qed.

  Lemma lm_vals_congr vs : (∀ l, l ∈ mjoin (val_locs <$> vs) → f l = g l) → lm_val f <$> vs = lm_val g <$> vs.
  Proof.
    intros H. apply list_fmap_ext. intros i v Hv. apply lm_val_congr. intros l Hl. apply H.
    apply elem_of_list_join. exists (val_locs v). split; [done|]. apply elem_of_list_fmap. exists v.
    split; [done|]. by eapply elem_of_list_lookup_2.
  Qed.

  Lemma lm_lty_congr t : f (lty_loc t) = g (lty_loc t) → lm_lty f t = lm_lty g t.
  Proof. unfold lm_lty. by intros ->. Qed.

  Lemma lm_le_congr le : (∀ l, l ∈ le_locs le → f l = g l) → lm_le f le = lm_le g le.
  Proof.
    destruct le as [R τ|l K|t|l K j t]; simpl; intros H; f_equal; try (apply H; set_solver);
      apply lm_lty_congr, H; set_solver.
  Qed.

  Lemma lm_expr_congr : (∀ e, (∀ l, l ∈ expr_locs e → f l = g l) → lm_expr f e = lm_expr g e) ∧
                        (∀ p, (∀ l, l ∈ pat_locs p → f l = g l) → lm_pat f p = lm_pat g p).
  Proof.
    apply (Expr_mutind (λ e, (∀ l, l ∈ expr_locs e → f l = g l) → lm_expr f e = lm_expr g e)
      (λ p, (∀ l, l ∈ pat_locs p → f l = g l) → lm_pat f p = lm_pat g p)); cbn [lm_expr lm_pat expr_locs pat_locs].
    - intros v H. f_equal. by apply lm_val_congr.
    - intros h locs args H. f_equal.
      + apply list_fmap_ext. intros i l Hl. apply H. apply elem_of_app. left. by eapply elem_of_list_lookup_2.
      + apply lm_vals_congr. intros l Hl. apply H. apply elem_of_app. by right.
    - intros K l args H. f_equal; [apply H; by left|]. apply lm_vals_congr. intros l' Hl. apply H. by right.
    - intros x t e1 e2 IH1 IH2 H. f_equal.
      + apply lm_lty_congr, H. by left.
      + apply IH1. intros l Hl. apply H. right. apply elem_of_app. by left.
      + apply IH2. intros l Hl. apply H. right. apply elem_of_app. by right.
    - intros l le e IH H. f_equal.
      + apply H. by left.
      + apply lm_le_congr. intros l' Hl. apply H. right. apply elem_of_app. by left.
      + apply IH. intros l' Hl. apply H. right. apply elem_of_app. by right.
    - intros R τ e IH H. f_equal. by apply IH.
    - intros v pats IH H. f_equal.
      + apply lm_val_congr. intros l Hl. apply H. apply elem_of_app. by left.
      + induction IH as [|p ps Hp _ IHps]; [done|]. simpl. f_equal.
        * apply Hp. intros l Hl. apply H. apply elem_of_app. right. simpl. apply elem_of_app. by left.
        * apply IHps. intros l Hl. apply H. apply elem_of_app. apply elem_of_app in Hl as [Hl|Hl]; [by left|].
          right. simpl. apply elem_of_app. by right.
    - intros K bs e IH H. f_equal.
      + apply list_fmap_ext. intros i b Hb. f_equal. apply lm_lty_congr, H. apply elem_of_app. left.
        apply elem_of_list_fmap. exists b. split; [done|]. by eapply elem_of_list_lookup_2.
      + apply IH. intros l Hl. apply H. apply elem_of_app. by right.
  Qed.
End lm_laws.

(** ** The atom map of a substitution *)

Lemma ls_atom_cases σ r a :
  ls_atom σ r a = a ∨ ∃ i t, ls_roots σ !! i = Some (a, r) ∧ ls_targets σ !! i = Some t ∧ ls_atom σ r a = loc_atom t.
Proof.
  unfold ls_atom. destruct (head (filter _ (ls_pairs σ))) as [p|] eqn:E; [|by left]. right.
  apply head_filter_Some in E as [Hp HR]. destruct (ls_pairs_elem σ p Hp) as (k & Hk & Ht).
  exists k, p.2. rewrite <-HR. by split_and!.
Qed.

Lemma ls_atom_not_root σ r a : a ∉ (ls_roots σ).*1 → ls_atom σ r a = a.
Proof.
  intros Ha. apply ls_atom_other. intros i Hi. apply Ha. apply elem_of_list_fmap. exists (a, r).
  split; [done|]. by eapply elem_of_list_lookup_2.
Qed.

Lemma ls_atom_root σ r a : a ∈ (ls_roots σ).*1 → par_TA σ (ls_atom σ r a).
Proof.
  intros Ha. destruct (ls_atom_cases σ r a) as [->|(i & t & _ & Ht & ->)]; [by left|].
  right. exists t. split; [by eapply elem_of_list_lookup_2|done].
Qed.

(** ** [σ_par] is a relocation *)

Theorem par_relocation σ R R' :
  ls_pos σ R' = None →
  IsRelocation (par_loc σ R R') (par_pos σ R) (par_MA σ) (par_TA σ) (par_MR σ R).
Proof.
  intros HR'. split.
  - intros [a [r p]]. unfold par_loc, par_pos. simpl. destruct (decide (r = R')) as [->|Hr]; simpl.
    + by rewrite HR'.
    + destruct (ls_pos σ r) as [ρ'|] eqn:E; [|done]. destruct (decide (r = R)); [done|].
      unfold ls_loc. simpl. by rewrite E.
  - intros [r p] π. unfold par_pos, pos_extend. simpl. destruct (ls_pos σ r); [|done].
    destruct (decide (r = R)); [done|]. simpl. by rewrite app_assoc.
  - intros [a [r p]] Ha Hr. unfold par_loc. simpl in *. destruct (decide (r = R')) as [->|Hr'].
    + by rewrite ls_atom_not_root.
    + destruct (ls_pos σ r) as [ρ'|] eqn:E; [|done]. destruct (decide (r = R)); [done|].
      exfalso. apply Hr. split; [by eexists|done].
  - intros [r p] Hr. unfold par_pos. simpl in *. destruct (ls_pos σ r) eqn:E; [|done].
    destruct (decide (r = R)); [done|]. exfalso. apply Hr. split; [by eexists|done].
  - intros [a [r p]] Ha. unfold par_loc. simpl in *. destruct (decide (r = R')); simpl; [by apply ls_atom_not_root|].
    destruct (ls_pos σ r) eqn:E; [|done]. destruct (decide (r = R)); [done|].
    unfold ls_loc. simpl. rewrite E. simpl. by apply ls_atom_not_root.
  - intros [a [r p]] Ha. unfold par_loc. simpl in *. destruct (decide (r = R')); simpl; [by apply ls_atom_root|].
    destruct (ls_pos σ r) eqn:E; [|by left]. destruct (decide (r = R)); [by left|].
    unfold ls_loc. simpl. rewrite E. simpl. by apply ls_atom_root.
Qed.

(** ** The factorization *)

Section split.
  Context (σ : LocSubst) (L L' : Atom) (R R' : Region) (π : Path).
  (** [σ]'s target position at [R] is the output's; [a_R(L)] is the output
      atom; the output region is no domain region of [σ]; the output atom
      is no root atom of [σ]. *)
  Context (HtpR : ls_pos σ R = Some (MkPos R' π)) (HaR : ls_atom σ R L = L')
    (HR'nd : ls_pos σ R' = None) (HL'nr : L' ∉ (ls_roots σ).*1).

  Notation sout := (ls_loc (sl_sigma L R L' R' π)).
  Notation par := (par_loc σ R R').

  Lemma split_RR' : R ≠ R'.
  Proof. intros ->. by rewrite HR'nd in HtpR. Qed.

  (** At every location not at the output region. *)
  Theorem comp_loc_off l : pos_region (loc_pos l) ≠ R' → par (sout l) = ls_loc σ l.
  Proof.
    rewrite (lsl_sl L R L' R' π l). destruct l as [a [r p]]. simpl. intros Hr'.
    unfold sl_loc, sl_atom, sl_pos, par_loc. simpl. destruct (decide (r = R)) as [->|Hr].
    - simpl. rewrite decide_True by done. unfold ls_loc. simpl. rewrite HtpR. f_equal.
      destruct (decide (R = R ∧ a = L)) as [[_ ->]|Ha]; [|done].
      rewrite HaR. by apply ls_atom_not_root.
    - simpl. rewrite decide_False by done. destruct (ls_pos σ r) eqn:E.
      + rewrite !decide_False by tauto. done.
      + rewrite decide_False by tauto. unfold ls_loc. simpl. by rewrite E.
  Qed.

  Corollary comp_loc l : is_Some (ls_pos σ (pos_region (loc_pos l))) → par (sout l) = ls_loc σ l.
  Proof. intros Hd. apply comp_loc_off. intros He. rewrite He, HR'nd in Hd. by destruct Hd. Qed.

  Theorem comp_pos_off ρ : pos_region ρ ≠ R' → par_pos σ R (sl_pos R R' π ρ) = ls_posact σ ρ.
  Proof.
    destruct ρ as [r p]. simpl. intros Hr'. unfold sl_pos, par_pos, ls_posact. simpl.
    destruct (decide (r = R)) as [->|Hr]; simpl.
    - rewrite HR'nd, HtpR. done.
    - destruct (ls_pos σ r); [by rewrite decide_False|done].
  Qed.

  Corollary comp_pos ρ : is_Some (ls_pos σ (pos_region ρ)) → par_pos σ R (sl_pos R R' π ρ) = ls_posact σ ρ.
  Proof. intros Hd. apply comp_pos_off. intros He. rewrite He, HR'nd in Hd. by destruct Hd. Qed.

  Theorem comp_expr e : (∀ l, l ∈ expr_locs e → pos_region (loc_pos l) ≠ R') →
    lm_expr par (ls_expr (sl_sigma L R L' R' π) e) = ls_expr σ e.
  Proof.
    intros H. rewrite !(proj1 (lm_expr_ls _)), (proj1 (lm_expr_comp _ _)).
    apply (proj1 (lm_expr_congr _ _)). intros l Hl. by apply comp_loc_off, H.
  Qed.

  Theorem comp_lty t : pos_region (loc_pos (lty_loc t)) ≠ R' → lm_lty par (ls_lty (sl_sigma L R L' R' π) t) = ls_lty σ t.
  Proof. intros H. unfold lm_lty, ls_lty. simpl. by rewrite comp_loc_off. Qed.

  Theorem comp_tenv (Γ : TEnv) : (∀ x t, Γ !! x = Some t → pos_region (loc_pos (lty_loc t)) ≠ R') →
    lm_tenv par (sl_tenv L R L' R' π Γ) = ls_lty σ <$> Γ.
  Proof.
    intros H. apply map_eq. intros x. unfold lm_tenv, sl_tenv. rewrite !lookup_fmap.
    destruct (Γ !! x) as [t|] eqn:E; simpl; [|done]. f_equal. apply comp_lty. by apply (H x).
  Qed.

  Theorem comp_locset (X : LocSet) : (∀ l, l ∈ X → pos_region (loc_pos l) ≠ R') →
    lm_locset par (sl_locset L R L' R' π X) = set_map (ls_loc σ) X.
  Proof.
    intros H. apply set_eq. intros y. unfold lm_locset, sl_locset. rewrite elem_of_map. split.
    - intros (z & -> & Hz). apply elem_of_map in Hz as (l & -> & Hl). apply elem_of_map. exists l.
      split; [|done]. by apply comp_loc_off, H.
    - intros (l & -> & Hl)%elem_of_map. exists (sout l). split; [by rewrite comp_loc_off by (by apply H)|].
      apply elem_of_map. by exists l.
  Qed.

  (** The source's domain: locations at domain regions of [σ]. *)
  Corollary comp_expr_dom e : (∀ l, l ∈ expr_locs e → is_Some (ls_pos σ (pos_region (loc_pos l)))) →
    lm_expr par (ls_expr (sl_sigma L R L' R' π) e) = ls_expr σ e.
  Proof. intros H. apply comp_expr. intros l Hl He. destruct (H l Hl) as [? E]. by rewrite He, HR'nd in E. Qed.

  (** A region no component touches: no domain region of [σ], and not the
      output region. Every location there is fixed by [σ], [σ_out] and
      [σ_par]. *)
  Theorem local_fixed l : ls_pos σ (pos_region (loc_pos l)) = None → pos_region (loc_pos l) ≠ R' →
    ls_loc σ l = l ∧ sout l = l ∧ par l = l.
  Proof.
    intros Hn Hr'. assert (HrR : pos_region (loc_pos l) ≠ R) by (intros He; by rewrite He, HtpR in Hn).
    split_and!.
    - unfold ls_loc. by rewrite Hn.
    - rewrite (lsl_sl L R L' R' π l). destruct l as [a [r p]]. unfold sl_loc, sl_atom, sl_pos. simpl in *.
      rewrite !decide_False by tauto. done.
    - unfold par_loc. rewrite decide_False by done. by rewrite Hn.
  Qed.

  (** Off the domain: at the output region, a location whose atom [a_R]
      moves is fixed by [σ] and moved by [σ_par ∘ σ_out]. *)
  Theorem comp_fails_at_out a p : ls_atom σ R a ≠ a →
    par (sout (MkLoc a (MkPos R' p))) ≠ ls_loc σ (MkLoc a (MkPos R' p)).
  Proof.
    intros Ha. pose proof split_RR' as HRR. assert (HRR' : R' ≠ R) by congruence. rewrite (lsl_sl L R L' R' π).
    unfold sl_loc, sl_atom, sl_pos, par_loc, ls_loc. simpl.
    rewrite (decide_False (P := R' = R)), (decide_False (P := R' = R ∧ a = L)) by tauto. simpl.
    rewrite decide_True by done. rewrite HR'nd. intros [= H]. by apply Ha.
  Qed.

  (** [σ_out]'s injectivity on supported locations and positions. *)
  Theorem sout_inj l1 l2 :
    pos_region (loc_pos l1) ≠ R' → (L' = L ∨ loc_atom l1 ≠ L') →
    pos_region (loc_pos l2) ≠ R' → (L' = L ∨ loc_atom l2 ≠ L') →
    sout l1 = sout l2 → l1 = l2.
  Proof.
    intros H1 H1' H2 H2'. apply (lsl_inj L R L' R' π split_RR'); split; try done; intros _ Ha; by destruct H1', H2'.
  Qed.

  Theorem sout_pos_inj ρ1 ρ2 : pos_region ρ1 ≠ R' → pos_region ρ2 ≠ R' → sl_pos R R' π ρ1 = sl_pos R R' π ρ2 → ρ1 = ρ2.
  Proof. apply sp_inj, split_RR'. Qed.
End split.

(** ** The call's own data *)

(** At a call, [σ = dapp_sigma ts locs]: the result root is the scheme's
    quantifier at [n = |args|] and the output location is [locs !! n].
    Well-formedness gives [HtpR] and [HaR]; the output region being no
    scheme region gives [HR'nd]; the output atom being no scheme atom gives
    [HL'nr]. *)
Lemma call_split_hyps ts locs L R lout :
  LSWF (dapp_sigma ts locs) →
  sch_quant ts !! length (sch_args ts) = Some (L, R) → locs !! length (sch_args ts) = Some lout →
  pos_region (loc_pos lout) ∉ (sch_quant ts).*2 → loc_atom lout ∉ (sch_quant ts).*1 →
  ls_pos (dapp_sigma ts locs) R = Some (MkPos (pos_region (loc_pos lout)) (pos_path (loc_pos lout))) ∧
  ls_atom (dapp_sigma ts locs) R L = loc_atom lout ∧
  ls_pos (dapp_sigma ts locs) (pos_region (loc_pos lout)) = None ∧
  loc_atom lout ∉ (ls_roots (dapp_sigma ts locs)).*1.
Proof.
  intros Hwf Hq Hl HR' HL'. split_and!.
  - rewrite (ls_pos_spec _ Hwf (length (sch_args ts)) L R lout Hq Hl). by destruct lout as [? []].
  - exact (ls_atom_spec _ Hwf (length (sch_args ts)) L R lout Hq Hl).
  - apply ls_pos_None. intros q Hq' He. apply HR'. apply elem_of_list_fmap. by exists q.
  - done.
Qed.
