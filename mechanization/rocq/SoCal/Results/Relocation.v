(** * Relocations: laws, and a location substitution as a relocation (def:locsubst)

    The induced actions ([SoCal.CallSplit]'s [lm_*]):
    - defining equations: a term's locations are rewritten one by one, in
      place ([lm_expr_locs]), its free variables and called names kept
      ([lm_expr_fv_calls]); a
      variable environment's bindings ([lm_tenv_lookup_eq]); a set's
      members ([elem_of_lm_locset]);
    - identity ([lm_expr_id], [lm_lty_id], [lm_tenv_id], [lm_locset_id]);
    - agreement: two maps agreeing on an object's locations act alike on it
      ([lm_expr_congr], [SoCal.Results.CallSplit]; [lm_tenv_congr],
      [lm_locset_congr]);
    - a relocation fixes every object whose locations are all unmoved,
      atom and region ([reloc_expr_fixed], [reloc_lty_fixed],
      [reloc_tenv_fixed], [reloc_locset_fixed]).

    A location substitution ([ls_relocation]): [ls_loc σ] with
    [ls_posact σ] is a relocation whose moved atoms are [σ]'s
    distinguished atoms, moved regions its domain regions, and target
    atoms its roots' and targets' atoms. The roots' atoms are needed: a
    distinguished atom standing at a domain region where it is not
    distinguished, or at no domain region, is kept, and is no target's
    atom in general ([SoCal.Examples.Relocation.exrl_TA_needs_roots]). The
    conditions hold of every [σ], well formed or not; [ls_relocation_wf]
    is the source's statement. No injectivity is used or concluded.

    [σ]'s actions are the relocation's: on located types and terms
    ([ls_lty_lm], [lm_expr_ls]), variable environments and location sets
    ([ls_tenv_lm], [ls_locset_lm]); at one root they are [SoCal.LocAction]'s
    ([sl_tenv_ls], [sl_locset_ls]).

    Nothing here concludes typing: a relocation's conditions constrain
    locations, not the environments a judgment reads ([SoCal.Relocate]
    states the separate contract under which a derivation is carried). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Syntax Envs Names Subst LocAction CallSplit Relocation Results.Subst
  Results.Rename Results.CallSplit.

(** ** Defining equations of the induced actions *)

Section lm.
  Context (f : Loc → Loc).

  Lemma lm_lty_eq τ l : lm_lty f (MkLTy τ l) = MkLTy τ (f l).
  Proof. done. Qed.

  Lemma lm_tenv_lookup_eq Γ x : lm_tenv f Γ !! x = lm_lty f <$> Γ !! x.
  Proof. apply lookup_fmap. Qed.

  Lemma elem_of_lm_locset (X : LocSet) y : y ∈ lm_locset f X ↔ ∃ l, y = f l ∧ l ∈ X.
  Proof. apply elem_of_map. Qed.

  Lemma lm_val_locs v : val_locs (lm_val f v) = f <$> val_locs v.
  Proof. by destruct v. Qed.

  Lemma lm_vals_locs vs : mjoin (val_locs <$> (lm_val f <$> vs)) = f <$> mjoin (val_locs <$> vs).
  Proof. induction vs as [|v vs IH]; [done|]. simpl. rewrite fmap_app, lm_val_locs. f_equal. apply IH. Qed.

  Lemma lm_le_locs le : le_locs (lm_le f le) = f <$> le_locs le.
  Proof. by destruct le. Qed.

  (** Every location of a term is rewritten, in place. *)
  Theorem lm_expr_locs :
    (∀ e, expr_locs (lm_expr f e) = f <$> expr_locs e) ∧ (∀ p, pat_locs (lm_pat f p) = f <$> pat_locs p).
  Proof.
    apply (Expr_mutind (λ e, expr_locs (lm_expr f e) = f <$> expr_locs e)
      (λ p, pat_locs (lm_pat f p) = f <$> pat_locs p)); cbn [lm_expr lm_pat expr_locs pat_locs].
    - intros v. apply lm_val_locs.
    - intros g locs args. by rewrite fmap_app, lm_vals_locs.
    - intros K l args. by rewrite lm_vals_locs.
    - intros x t e1 e2 IH1 IH2. by rewrite fmap_cons, fmap_app, IH1, IH2.
    - intros l le e IH. by rewrite fmap_cons, fmap_app, lm_le_locs, IH.
    - done.
    - intros v pats IH. rewrite fmap_app, lm_val_locs. f_equal.
      induction IH as [|p ps Hp _ IHps]; [done|]. simpl. by rewrite fmap_app, Hp, IHps.
    - intros K bs e IH. rewrite fmap_app, IH. f_equal. rewrite <-!list_fmap_compose. by apply list_fmap_ext.
  Qed.

  Lemma lm_val_fv v : val_fv (lm_val f v) = val_fv v.
  Proof. by destruct v. Qed.

  Lemma mjoin_fv_lm vs : mjoin (val_fv <$> (lm_val f <$> vs)) = mjoin (val_fv <$> vs).
  Proof. induction vs as [|v vs IH]; [done|]. simpl. rewrite lm_val_fv. f_equal. done. Qed.

  (** Term variables and called names are untouched. *)
  Theorem lm_expr_fv_calls :
    (∀ e, expr_fv (lm_expr f e) = expr_fv e ∧ expr_calls (lm_expr f e) = expr_calls e) ∧
    (∀ p, pat_fv (lm_pat f p) = pat_fv p ∧ pat_calls (lm_pat f p) = pat_calls p).
  Proof.
    apply (Expr_mutind (λ e, expr_fv (lm_expr f e) = expr_fv e ∧ expr_calls (lm_expr f e) = expr_calls e)
      (λ p, pat_fv (lm_pat f p) = pat_fv p ∧ pat_calls (lm_pat f p) = pat_calls p)); simpl.
    - intros v. by rewrite lm_val_fv.
    - intros g locs args. by rewrite mjoin_fv_lm.
    - intros K l args. by rewrite mjoin_fv_lm.
    - intros x t e1 e2 [-> ->] [-> ->]. done.
    - intros l le e [-> ->]. done.
    - intros R τ e [-> ->]. done.
    - intros v pats IH. rewrite lm_val_fv.
      assert (H : mjoin (List.map pat_fv (List.map (lm_pat f) pats)) = mjoin (List.map pat_fv pats) ∧
                  mjoin (List.map pat_calls (List.map (lm_pat f) pats)) = mjoin (List.map pat_calls pats)).
      { induction IH as [|p ps [H1 H2] _ [IH1 IH2]]; [done|]. simpl. rewrite H1, H2, IH1, IH2. done. }
      destruct H as [-> ->]. done.
    - intros K bs e [H1 H2]. rewrite H1, H2. split; [|done].
      assert (Hb : ((λ b : Var * LTy, (b.1, lm_lty f b.2)) <$> bs).*1 = bs.*1)
        by (rewrite <-list_fmap_compose; by apply list_fmap_ext).
      rewrite Hb. done.
  Qed.
End lm.

(** ** Identity *)

Lemma lm_lty_id t : lm_lty (λ l, l) t = t.
Proof. by destruct t. Qed.

Lemma lm_le_id le : lm_le (λ l, l) le = le.
Proof. destruct le; simpl; rewrite ?lm_lty_id; done. Qed.

Lemma lm_val_id v : lm_val (λ l, l) v = v.
Proof. by destruct v. Qed.

Theorem lm_expr_id : (∀ e, lm_expr (λ l, l) e = e) ∧ (∀ p, lm_pat (λ l, l) p = p).
Proof.
  apply (Expr_mutind (λ e, lm_expr (λ l, l) e = e) (λ p, lm_pat (λ l, l) p = p)); cbn [lm_expr lm_pat].
  - intros v. by rewrite lm_val_id.
  - intros g locs args. f_equal; [apply list_fmap_id|]. rewrite <-(list_fmap_id args) at 2.
    apply list_fmap_ext. intros _ v _. apply lm_val_id.
  - intros K l args. f_equal. rewrite <-(list_fmap_id args) at 2. apply list_fmap_ext. intros _ v _. apply lm_val_id.
  - intros x t e1 e2 -> ->. by rewrite lm_lty_id.
  - intros l le e ->. by rewrite lm_le_id.
  - by intros R τ e ->.
  - intros v pats IH. rewrite lm_val_id. f_equal. induction IH as [|p ps Hp _ IHps]; [done|]. simpl. by rewrite Hp, IHps.
  - intros K bs e ->. f_equal. rewrite <-(list_fmap_id bs) at 2. apply list_fmap_ext. intros _ [x t] _.
    simpl. by rewrite lm_lty_id.
Qed.

Lemma lm_tenv_id Γ : lm_tenv (λ l, l) Γ = Γ.
Proof. unfold lm_tenv. rewrite <-(map_fmap_id Γ) at 2. apply map_fmap_ext. intros. apply lm_lty_id. Qed.

Lemma lm_locset_id (X : LocSet) : lm_locset (λ l, l) X = X.
Proof. unfold lm_locset. set_solver. Qed.

(** ** Agreement *)

Lemma lm_tenv_congr f g Γ : (∀ x t, Γ !! x = Some t → f (lty_loc t) = g (lty_loc t)) → lm_tenv f Γ = lm_tenv g Γ.
Proof. intros H. apply map_fmap_ext. intros x t Hx. by apply lm_lty_congr, (H x). Qed.

Lemma lm_locset_congr f g (X : LocSet) : (∀ l, l ∈ X → f l = g l) → lm_locset f X = lm_locset g X.
Proof.
  intros H. apply set_eq. intros y. rewrite !elem_of_lm_locset. split; intros (l & -> & Hl); exists l; by rewrite (H l Hl).
Qed.

(** ** A relocation fixes what it does not move *)

Section reloc.
  Context (f : Loc → Loc) (g : Pos → Pos) (MA TA : Atom → Prop) (MR : Region → Prop).
  Context (HR : IsRelocation f g MA TA MR).

  Definition Unmoved (l : Loc) : Prop := ¬ MA (loc_atom l) ∧ ¬ MR (pos_region (loc_pos l)).

  Lemma reloc_fixes l : Unmoved l → f l = l.
  Proof. intros [Ha Hr]. by apply (rel_fix _ _ _ _ _ HR). Qed.

  (** The atom of an image: kept, or a moved atom sent to a target atom
      (at a decidable [MA]; the conditions themselves ask none). *)
  Lemma reloc_atom_cases `{∀ a, Decision (MA a)} l :
    loc_atom (f l) = loc_atom l ∨ (MA (loc_atom l) ∧ TA (loc_atom (f l))).
  Proof.
    destruct (decide (MA (loc_atom l))) as [Hm|Hm]; [right; split; [done|by apply (rel_tgt _ _ _ _ _ HR)]|].
    left. by apply (rel_atom _ _ _ _ _ HR).
  Qed.

  Theorem reloc_expr_fixed e : (∀ l, l ∈ expr_locs e → Unmoved l) → lm_expr f e = e.
  Proof.
    intros H. rewrite <-(proj1 lm_expr_id e) at 2. apply (proj1 (lm_expr_congr f (λ l, l))).
    intros l Hl. by apply reloc_fixes, H.
  Qed.

  Lemma reloc_lty_fixed t : Unmoved (lty_loc t) → lm_lty f t = t.
  Proof. intros H. destruct t. unfold lm_lty. simpl in *. by rewrite reloc_fixes. Qed.

  Lemma reloc_tenv_fixed Γ : (∀ x t, Γ !! x = Some t → Unmoved (lty_loc t)) → lm_tenv f Γ = Γ.
  Proof.
    intros H. rewrite <-(lm_tenv_id Γ) at 2. apply lm_tenv_congr. intros x t Hx. by apply reloc_fixes, (H x).
  Qed.

  Lemma reloc_locset_fixed (X : LocSet) : (∀ l, l ∈ X → Unmoved l) → lm_locset f X = X.
  Proof. intros H. rewrite <-(lm_locset_id X) at 2. apply lm_locset_congr. intros l Hl. by apply reloc_fixes, H. Qed.
End reloc.

(** ** A location substitution is a relocation *)

Lemma ls_MR_iff σ r : ls_MR σ r ↔ (∃ q, q ∈ ls_roots σ ∧ q.2 = r).
Proof. unfold ls_MR. rewrite elem_of_list_fmap. naive_solver. Qed.

(** At a well-formed [σ], a region is a domain region exactly when [σ]
    has a target position there. (Without equal lengths a root may have no
    target; [ls_relocation] does not need this.) *)
Lemma ls_MR_pos σ r : LSWF σ → ls_MR σ r ↔ is_Some (ls_pos σ r).
Proof.
  intros Hwf. rewrite ls_MR_iff. split.
  - intros ([L r0] & Hq & Heq). simpl in Heq. subst r0. apply elem_of_list_lookup_1 in Hq as [i Hi].
    pose proof Hwf as (Hlen & _). destruct (lookup_lt_is_Some_2 (ls_targets σ) i) as [t Ht].
    { rewrite <-Hlen. by eapply lookup_lt_Some. }
    eexists. by apply (ls_pos_spec σ Hwf i L r t).
  - intros [ρ Hρ]. apply ls_pos_Some in Hρ as (i & L & t & Hr & _ & _). exists (L, r).
    split; [by eapply elem_of_list_lookup_2|done].
Qed.

Theorem ls_relocation σ : IsRelocation (ls_loc σ) (ls_posact σ) (ls_MA σ) (ls_TA σ) (ls_MR σ).
Proof.
  assert (Hnd : ∀ r, ¬ ls_MR σ r → ∀ q, q ∈ ls_roots σ → q.2 ≠ r).
  { intros r Hr q Hq <-. apply Hr, ls_MR_iff. by exists q. }
  split.
  - apply ls_posact_loc.
  - apply ls_posact_extend.
  - intros l _ Hr. apply ls_loc_other. by apply Hnd.
  - intros ρ Hr. apply ls_posact_other. by apply Hnd.
  - intros l Ha. unfold ls_loc. destruct (ls_pos σ _); simpl; [by apply ls_atom_not_root|done].
  - intros l Ha. unfold ls_loc. destruct (ls_pos σ _); simpl; [by apply ls_atom_root|by left].
Qed.

(** def:locsubst: the action of a well-formed location substitution is a
    relocation, its distinguished atoms moved, its domain regions moved, its
    roots' and targets' atoms the target atoms. *)
Corollary ls_relocation_wf σ : LSWF σ → IsRelocation (ls_loc σ) (ls_posact σ) (ls_MA σ) (ls_TA σ) (ls_MR σ).
Proof. intros _. apply ls_relocation. Qed.

(** ** [σ]'s actions are the relocation's *)

Lemma ls_lty_lm σ t : ls_lty σ t = lm_lty (ls_loc σ) t.
Proof. done. Qed.

Lemma ls_tenv_lm σ Γ : ls_tenv σ Γ = lm_tenv (ls_loc σ) Γ.
Proof. done. Qed.

Lemma ls_locset_lm σ X : ls_locset σ X = lm_locset (ls_loc σ) X.
Proof. done. Qed.

Lemma ls_expr_lm σ e : ls_expr σ e = lm_expr (ls_loc σ) e.
Proof. apply (proj1 (lm_expr_ls σ)). Qed.

(** At one root: [SoCal.LocAction]'s actions. *)
Lemma sl_tenv_ls L R L' R' π Γ : sl_tenv L R L' R' π Γ = ls_tenv (sl_sigma L R L' R' π) Γ.
Proof. done. Qed.

Lemma sl_locset_ls L R L' R' π X : sl_locset L R L' R' π X = ls_locset (sl_sigma L R L' R' π) X.
Proof. done. Qed.

(** The sets agree with [SoCal.CallSplit]'s [σ_par] sets. *)
Lemma ls_MA_par σ a : ls_MA σ a ↔ par_MA σ a.
Proof. done. Qed.

Lemma ls_TA_par σ a : ls_TA σ a ↔ par_TA σ a.
Proof. done. Qed.
