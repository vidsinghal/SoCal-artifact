(** * Configuration well-formedness is equivariant (thm:equivariance, item 2)

    [⊢ ⟨Θ;S;M;e⟩ : τ] at [b] holds iff [⊢ ⟨πΘ;πS;πM;πe⟩ : τ] at [πb], read at
    the declarations [π FD] ([CfgWF_pm]), for every name permutation [π],
    with no further hypothesis. The witness is carried node for node and
    component by component ([CfgWFAt_pm_fwd]); the converse takes an arbitrary
    witness of the permuted configuration to one of the original through the
    inverse permutation ([CfgWFAt_pm_bwd]).

    Each item of def:cfgwf:
    - [⊢data] names no atom, region or variable: unchanged;
    - the declarations' [⊢fun] derivations and the configuration's typing
      derivation: the typing item (thm:equivariance item 1,
      [SoCal.Results.PermTyping]);
    - discharge: set by set;
    - binder uniqueness and scope discipline ([SinglyBoundAgainst]): every
      name its conditions test is an atom or a region (a binding site's name,
      [sites_binders]; a scheme's quantified names). Their occurrence lists
      ([expr_names], [fundecl_names]) also list term variables and function
      names (a call's [NVar f], a declaration's name), which the action does
      not carry as names; but a test of an atom or a region against such a
      list never reads a variable entry. So the condition is carried with no
      hypothesis on function names ([NVRel], [expr_names_nv]);
    - environment-name containment ([Grounded]): it tests atoms and regions
      only, by the same lists;
    - the invariant: the write log, [⊢data], the fourteen clauses of store
      well-formedness ([SoCal.Results.PermStoreWF]) and adequacy of [Θ] for the
      complete frame (components, runtime state, declarations and bootstrap
      data);
    - the bootstrap binding;
    - formation: the location map's typed keys and distinct key atoms, and
      both allocation environments of their sort.

    Function names. The source's permutation fixes the declared function
    names (def:name-permutation). This item does not use that condition: the
    action leaves a call's function position and a declaration's name in
    place, the typing item needs no condition on them, and the conditions
    above read no variable. The condition, with the fact that a well-typed
    term calls only declared functions, is what the step item will need where
    freshness reads a term's whole occurrence list. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Results.Store Syntax Names Results.Names Envs Results.Envs
  Resolve Traversal Deriv Typing Results.Typing Chains Rename Results.Rename Admission Results.Admission
  Results.ScopeTransport Coherent Alloc StoreWF Results.StoreWF Perm Results.PermLaws Results.PermTyping
  Results.PermStore Results.PermStoreWF Results.MapFresh.

Lemma sort_of_pm pm n : sort_of (pm_name pm n) = sort_of n.
Proof. by destruct n. Qed.

Lemma mjoin_fmap_exact {A B} (h' h : A → list B) (k : A → A) (g : B → B) (l : list A) :
  (∀ x, h' (k x) = g <$> h x) → mjoin (h' <$> (k <$> l)) = g <$> mjoin (h <$> l).
Proof. intros H. induction l as [|x l IH]; [done|]. rewrite !fmap_cons. simpl. by rewrite fmap_app, IH, H. Qed.

Lemma mjoin_map_exact {A B} (h' h : A → list B) (k : A → A) (g : B → B) (l : list A) :
  (∀ x, x ∈ l → h' (k x) = g <$> h x) → mjoin (List.map h' (List.map k l)) = g <$> mjoin (List.map h l).
Proof.
  intros H. induction l as [|x l IH]; [done|]. cbn [List.map]. simpl.
  rewrite fmap_app, IH, H; [done|by left|]. intros y Hy. apply H. by right.
Qed.

(** ** Occurrence lists, read at atoms and regions *)

Section names.
  Context (pm : NamePerm).
  Local Notation pm' := (perm_inv pm).

  (** The atom and region entries of an occurrence list. *)
  Definition nv (l : list Name) : list Name := filter (λ n, sort_of n ≠ 2) l.

  (** [l'] lists the images of [l]'s atoms and regions, in order; its
      variable entries are unconstrained. *)
  Definition NVRel (l' l : list Name) : Prop := nv l' = pm_name pm <$> nv l.

  Local Arguments nv : simpl never.
  Local Arguments NVRel : simpl never.

  Lemma nv_fmap l : nv (pm_name pm <$> l) = pm_name pm <$> nv l.
  Proof.
    induction l as [|n l IH]; [done|]. unfold nv in *. rewrite fmap_cons, !filter_cons.
    destruct (decide (sort_of n ≠ 2)) as [H|H], (decide (sort_of (pm_name pm n) ≠ 2)) as [H'|H'];
      rewrite ?sort_of_pm in H'; try contradiction; [by rewrite fmap_cons, IH|done].
  Qed.

  Lemma NVRel_exact l : NVRel (pm_name pm <$> l) l.
  Proof. apply nv_fmap. Qed.
  Lemma NVRel_nil : NVRel [] [].
  Proof. done. Qed.
  Lemma NVRel_app a' a b' b : NVRel a' a → NVRel b' b → NVRel (a' ++ b') (a ++ b).
  Proof. unfold NVRel, nv. rewrite !filter_app, fmap_app. congruence. Qed.
  Lemma NVRel_var x y l' l : NVRel l' l → NVRel (NVar y :: l') (NVar x :: l).
  Proof. unfold NVRel, nv. rewrite !filter_cons_False; [done| |]; cbn; intros H; by apply H. Qed.
  Lemma NVRel_cons n l' l : NVRel l' l → NVRel (pm_name pm n :: l') (n :: l).
  Proof. intros H. apply (NVRel_app [pm_name pm n] [n]); [apply (NVRel_exact [n])|done]. Qed.
  Lemma NVRel_vars (xs ys : list Var) : NVRel (NVar <$> ys) (NVar <$> xs).
  Proof.
    assert (Hn : ∀ zs : list Var, nv (NVar <$> zs) = []).
    { intros zs. induction zs as [|z zs IH]; [done|]. unfold nv in *. rewrite fmap_cons, filter_cons_False; [done|].
      cbn. intros H. by apply H. }
    unfold NVRel. by rewrite !Hn.
  Qed.

  Lemma NVRel_mjoin {A} (h' h : A → list Name) (k : A → A) xs :
    (∀ x, NVRel (h' (k x)) (h x)) → NVRel (mjoin (h' <$> (k <$> xs))) (mjoin (h <$> xs)).
  Proof.
    intros H. induction xs as [|x xs IH]; [apply NVRel_nil|]. rewrite !fmap_cons.
    change (NVRel (h' (k x) ++ mjoin (h' <$> (k <$> xs))) (h x ++ mjoin (h <$> xs))). by apply NVRel_app.
  Qed.

  Lemma NVRel_mjoin_map {A} (h' h : A → list Name) (k : A → A) xs :
    (∀ x, x ∈ xs → NVRel (h' (k x)) (h x)) → NVRel (mjoin (List.map h' (List.map k xs))) (mjoin (List.map h xs)).
  Proof.
    intros H. induction xs as [|x xs IH]; [apply NVRel_nil|]. cbn [List.map].
    change (NVRel (h' (k x) ++ mjoin (List.map h' (List.map k xs))) (h x ++ mjoin (List.map h xs))).
    apply NVRel_app; [apply H; by left|]. apply IH. intros y Hy. apply H. by right.
  Qed.

  (** At an atom or a region, membership is carried exactly. *)
  Lemma NVRel_elem l' l n : NVRel l' l → sort_of n ≠ 2 → n ∈ l' ↔ pm_name pm' n ∈ l.
  Proof.
    intros H Hn. assert (E : ∀ m k, sort_of m ≠ 2 → m ∈ k ↔ m ∈ nv k).
    { intros m k Hm. unfold nv. rewrite elem_of_list_filter. tauto. }
    rewrite (E n l' Hn), H, elem_of_pm_names, <-E; [done|]. by rewrite sort_of_pm.
  Qed.

  Lemma pos_names_pm ρ : pos_names (pm_pos pm ρ) = pm_name pm <$> pos_names ρ.
  Proof. done. Qed.

  Lemma expr_names_nv :
    (∀ e, NVRel (expr_names (pm_expr pm e)) (expr_names e)) ∧
    (∀ p, NVRel (pat_names (pm_pat pm p)) (pat_names p)).
  Proof.
    apply (Expr_mutind (λ e, NVRel (expr_names (pm_expr pm e)) (expr_names e))
                       (λ p, NVRel (pat_names (pm_pat pm p)) (pat_names p))); cbn [pm_expr pm_pat expr_names pat_names].
    - intros v. rewrite val_names_pm. apply NVRel_exact.
    - intros f locs args. apply NVRel_var. apply NVRel_app.
      + apply (NVRel_mjoin loc_names loc_names (pm_loc pm)). intros l. rewrite loc_names_pm. apply NVRel_exact.
      + apply (NVRel_mjoin val_names val_names (pm_val pm)). intros v. rewrite val_names_pm. apply NVRel_exact.
    - intros K l args. apply NVRel_app; [rewrite loc_names_pm; apply NVRel_exact|].
      apply (NVRel_mjoin val_names val_names (pm_val pm)). intros v. rewrite val_names_pm. apply NVRel_exact.
    - intros x t e1 e2 IH1 IH2. apply NVRel_var. apply NVRel_app; [rewrite lty_names_pm; apply NVRel_exact|].
      by apply NVRel_app.
    - intros l le e IH. apply NVRel_app; [rewrite loc_names_pm; apply NVRel_exact|].
      apply NVRel_app; [rewrite locexpr_names_pm; apply NVRel_exact|done].
    - intros R τ e IH. apply (NVRel_cons (NRegion R)), IH.
    - intros v pats IH. apply NVRel_app; [rewrite val_names_pm; apply NVRel_exact|].
      apply NVRel_mjoin_map. rewrite Forall_forall in IH. done.
    - intros K bs e IH. apply NVRel_app; [|done].
      apply (NVRel_mjoin (λ b : Var * LTy, NVar b.1 :: lty_names b.2) (λ b : Var * LTy, NVar b.1 :: lty_names b.2)
               (pm_binder pm)).
      intros [x t]. cbn [pm_binder fst snd]. apply NVRel_var. rewrite lty_names_pm. apply NVRel_exact.
  Qed.

  Lemma scheme_names_pm ts : scheme_names (pm_scheme pm ts) = pm_name pm <$> scheme_names ts.
  Proof.
    unfold scheme_names, pm_scheme. cbn [sch_quant sch_args sch_res]. rewrite !fmap_app.
    rewrite (mjoin_fmap_exact (λ q : Atom * Region, [NAtom q.1; NRegion q.2]) (λ q : Atom * Region, [NAtom q.1; NRegion q.2])
      (λ q : Atom * Region, (pa pm q.1, pr pm q.2)) (pm_name pm)); [|by intros [a R]].
    rewrite (mjoin_fmap_exact lty_names lty_names (pm_lty pm) (pm_name pm)); [|apply lty_names_pm].
    by rewrite lty_names_pm.
  Qed.

  Lemma quant_names_pm ts : quant_names (pm_scheme pm ts) = pm_name pm <$> quant_names ts.
  Proof.
    unfold quant_names, pm_scheme. cbn [sch_quant]. rewrite fmap_app, <-!list_fmap_compose. f_equal; try (rewrite <-?list_fmap_compose; by apply list_fmap_ext).
  Qed.

  Lemma quant_names_sort ts n : n ∈ quant_names ts → sort_of n ≠ 2.
  Proof. unfold quant_names. rewrite elem_of_app, !elem_of_list_fmap. by intros [(a & -> & _)|(R & -> & _)]. Qed.

  Lemma fundecl_names_nv fd : NVRel (fundecl_names (pm_fd pm fd)) (fundecl_names fd).
  Proof.
    unfold fundecl_names, pm_fd. cbn [fd_name fd_scheme fd_params fd_body]. apply NVRel_var.
    apply NVRel_app; [rewrite scheme_names_pm; apply NVRel_exact|]. apply NVRel_app; [|apply expr_names_nv].
    apply (NVRel_vars (fd_params fd) (pv pm <$> fd_params fd)).
  Qed.

  Lemma fundecls_names_nv FD : NVRel (fundecls_names (pm_funs pm FD)) (fundecls_names FD).
  Proof. unfold fundecls_names, pm_funs. apply NVRel_mjoin. apply fundecl_names_nv. Qed.

  Lemma elem_of_menv_names_pm M n : n ∈ menv_names (pm_menv pm M) ↔ pm_name pm' n ∈ menv_names M.
  Proof.
    rewrite !elem_of_menv_names. split.
    - intros (l & c & Hl & Hn). rewrite lookup_pm_menv' in Hl. exists (pm_loc pm' l), c. split; [done|].
      rewrite (loc_names_pm pm'). by apply elem_of_list_fmap_1.
    - intros (l & c & Hl & Hn). exists (pm_loc pm l), c. rewrite lookup_pm_menv. split; [done|].
      rewrite loc_names_pm, elem_of_pm_names. done.
  Qed.

  Lemma store_names_pm S : store_names (pm_store pm S) = pm_name pm <$> store_names S.
  Proof. unfold store_names, pm_store. apply mjoin_fmap_exact. by intros [a K]. Qed.

  Lemma StaticOcc_pm G Ω a : StaticOcc (pm_tyctx pm G) (pm_alctx pm Ω) a ↔ StaticOcc G Ω (pm_name pm' a).
  Proof.
    destruct G as [Γ Σ C], Ω as [A N U]. unfold StaticOcc. simpl.
    rewrite tenv_names_pm, locset_names_pm, cenv_names_pm, AEnvOcc_pm, !locset_names_pm. done.
  Qed.
End names.

Global Arguments nv : simpl never.
Global Arguments NVRel : simpl never.

(** ** Environment-name containment (def:grounded) *)

Section grounded.
  Context (pm : NamePerm).
  Local Notation pm' := (perm_inv pm).

  Lemma Grounded_pm_fwd G Ω M e FD :
    Grounded G Ω M e FD → Grounded (pm_tyctx pm G) (pm_alctx pm Ω) (pm_menv pm M) (pm_expr pm e) (pm_funs pm FD).
  Proof.
    intros H a Ha Hocc. rewrite StaticOcc_pm in Hocc.
    assert (Ha' : sort_of (pm_name pm' a) ≠ 2) by (by rewrite sort_of_pm).
    specialize (H _ Ha' Hocc). rewrite !elem_of_app in H |- *.
    rewrite elem_of_menv_names_pm, (NVRel_elem pm _ _ _ (proj1 (expr_names_nv pm) e) Ha),
      (NVRel_elem pm _ _ _ (fundecls_names_nv pm FD) Ha). done.
  Qed.
End grounded.

(** ** Binder uniqueness and scope discipline (def:singlybound) *)

Section singly.
  Context (pm : NamePerm).
  Local Notation pm' := (perm_inv pm).

  Lemma expr_binders_pm :
    (∀ e, expr_binders (pm_expr pm e) = pm_name pm <$> expr_binders e) ∧
    (∀ p, pat_binders_names (pm_pat pm p) = pm_name pm <$> pat_binders_names p).
  Proof.
    apply (Expr_mutind (λ e, expr_binders (pm_expr pm e) = pm_name pm <$> expr_binders e)
                       (λ p, pat_binders_names (pm_pat pm p) = pm_name pm <$> pat_binders_names p));
      cbn [pm_expr pm_pat expr_binders pat_binders_names]; try done.
    - intros x t e1 e2 IH1 IH2. by rewrite fmap_cons, fmap_app, IH1, IH2.
    - intros l le e IH. by rewrite fmap_cons, IH.
    - intros R τ e IH. by rewrite fmap_cons, IH.
    - intros v pats IH. apply mjoin_map_exact. rewrite Forall_forall in IH. done.
    - intros K bs e IH. rewrite fmap_app, IH. f_equal. apply mjoin_fmap_exact. by intros [x t].
  Qed.

  Lemma atoms_of_pm l : atoms_of (pm_name pm <$> l) = pa pm <$> atoms_of l.
  Proof. induction l as [|n l IH]; [done|]. destruct n; cbn; [f_equal|..]; exact IH. Qed.
  Lemma regions_of_pm l : regions_of (pm_name pm <$> l) = pr pm <$> regions_of l.
  Proof. induction l as [|n l IH]; [done|]. destruct n; cbn; [|f_equal|]; exact IH. Qed.

  Lemma remove_dups_pr l : remove_dups (pr pm <$> l) = pr pm <$> remove_dups l.
  Proof.
    induction l as [|x l IH]; [done|]. rewrite fmap_cons. cbn [remove_dups]. rewrite IH.
    repeat case_decide; rewrite ?(elem_of_list_fmap_inj (pr pm)) in *; try done; try (by rewrite fmap_cons).
  Qed.

  Lemma sb_atoms_pm e FD Lb : sb_atoms (pm_expr pm e) (pm_funs pm FD) (pa pm Lb) = pa pm <$> sb_atoms e FD Lb.
  Proof.
    unfold sb_atoms, pm_funs. rewrite (proj1 expr_binders_pm), atoms_of_pm, !fmap_app. f_equal. f_equal.
    apply mjoin_fmap_exact. intros fd. unfold pm_fd. cbn [fd_scheme fd_body]. unfold pm_scheme. cbn [sch_quant].
    rewrite (proj1 expr_binders_pm), atoms_of_pm, fmap_app. f_equal; try (rewrite <-!list_fmap_compose; by apply list_fmap_ext).
  Qed.

  Lemma sb_regions_pm e FD Rb : sb_regions (pm_expr pm e) (pm_funs pm FD) (pr pm Rb) = pr pm <$> sb_regions e FD Rb.
  Proof.
    unfold sb_regions, pm_funs. rewrite (proj1 expr_binders_pm), regions_of_pm, !fmap_app. f_equal. f_equal.
    apply mjoin_fmap_exact. intros fd. unfold pm_fd. cbn [fd_scheme fd_body]. unfold pm_scheme. cbn [sch_quant].
    rewrite (proj1 expr_binders_pm), regions_of_pm, fmap_app. f_equal. rewrite <-remove_dups_pr. f_equal.
    rewrite <-!list_fmap_compose. by apply list_fmap_ext.
  Qed.

  (** A binding site of the image is the image of a site: its name and body
      exactly, its outside occurrences at atoms and regions. *)
  Definition SiteRel (s' s : Site) : Prop := s'.1.1 = pm_name pm s.1.1 ∧ s'.1.2 = pm_expr pm s.1.2 ∧ NVRel pm s'.2 s.2.

  Lemma Forall2_site_out pre' pre post' post l' l :
    NVRel pm pre' pre → NVRel pm post' post → Forall2 SiteRel l' l →
    Forall2 SiteRel (site_out pre' post' <$> l') (site_out pre post <$> l).
  Proof.
    intros Hpre Hpost H. apply Forall2_fmap. eapply Forall2_impl; [exact H|].
    intros [[n' bd'] o'] [[n bd] o] (Hn & Hb & Ho). unfold site_out. cbn [fst snd] in *. split_and!; try done.
    apply NVRel_app; [done|]. by apply NVRel_app.
  Qed.

  Lemma delete_map_pm i ps : delete i (List.map (pm_pat pm) ps) = List.map (pm_pat pm) (delete i ps).
  Proof. revert i. induction ps as [|p ps IH]; intros [|i]; simpl; try done. by rewrite IH. Qed.

  Lemma others_nv ps i : NVRel pm (others (List.map (pm_pat pm) ps) i) (others ps i).
  Proof.
    unfold others. rewrite delete_map_pm. apply NVRel_mjoin_map. intros p _. apply expr_names_nv.
  Qed.

  Lemma Forall2_site_go pre' pre i ps :
    (∀ p, p ∈ ps → Forall2 SiteRel (pat_sites (pm_pat pm p)) (pat_sites p)) → (∀ i, NVRel pm (pre' i) (pre i)) →
    Forall2 SiteRel (site_go pat_sites pre' i (List.map (pm_pat pm) ps)) (site_go pat_sites pre i ps).
  Proof.
    intros Hp Hpre. revert i. induction ps as [|p ps IH]; intros i; cbn [site_go List.map]; [constructor|].
    apply Forall2_app.
    - apply Forall2_site_out; [done|apply NVRel_nil|]. apply Hp. by left.
    - apply IH. intros q Hq. apply Hp. by right.
  Qed.

  Lemma Forall2_imap {A} (f' f : nat → A → Site) (l : list A) :
    (∀ i x, SiteRel (f' i x) (f i x)) → Forall2 SiteRel (imap f' l) (imap f l).
  Proof.
    revert f' f. induction l as [|x l IH]; intros f' f H; [constructor|]. rewrite !imap_cons. constructor; [apply H|].
    apply IH. intros i y. apply H.
  Qed.

  Lemma bs_names_pm bs : bs_names (pm_binder pm <$> bs) = pm_name pm <$> bs_names bs.
  Proof. unfold bs_names. apply mjoin_fmap_exact. intros [x t]. cbn. by rewrite lty_names_pm. Qed.

  Lemma bs_names_but_pm bs h : bs_names_but (pm_binder pm <$> bs) h = pm_name pm <$> bs_names_but bs h.
  Proof.
    revert h. induction bs as [|b bs IH]; intros [|h]; rewrite ?fmap_cons; cbn [bs_names_but]; try done.
    - rewrite bs_names_pm, fmap_app. done.
    - rewrite IH, fmap_app. cbn [pm_binder fst snd]. by rewrite lty_names_pm.
  Qed.

  Lemma sites_pm :
    (∀ e, Forall2 SiteRel (sites (pm_expr pm e)) (sites e)) ∧
    (∀ p, Forall2 SiteRel (pat_sites (pm_pat pm p)) (pat_sites p)).
  Proof.
    apply (Expr_mutind (λ e, Forall2 SiteRel (sites (pm_expr pm e)) (sites e))
                       (λ p, Forall2 SiteRel (pat_sites (pm_pat pm p)) (pat_sites p)));
      cbn [pm_expr pm_pat sites pat_sites]; try (intros; by constructor).
    - intros x t e1 e2 IH1 IH2. apply Forall2_app; apply Forall2_site_out; try done;
        try apply NVRel_nil; try apply expr_names_nv;
        (apply NVRel_var; try apply NVRel_app; first [rewrite lty_names_pm; apply NVRel_exact|apply expr_names_nv]).
    - intros l le e IH. constructor.
      + split_and!; try done. cbn [fst snd]. apply NVRel_app; [rewrite loc_pos_pm, pos_names_pm; apply NVRel_exact|].
        rewrite locexpr_names_pm. apply NVRel_exact.
      + apply Forall2_site_out; [|apply NVRel_nil|done]. apply NVRel_app; [rewrite loc_names_pm; apply NVRel_exact|].
        rewrite locexpr_names_pm. apply NVRel_exact.
    - intros R τ e IH. constructor.
      + split_and!; try done; apply NVRel_nil.
      + apply Forall2_site_out; [|apply NVRel_nil|done]. apply (NVRel_cons pm (NRegion R)), NVRel_nil.
    - intros v pats IH. apply Forall2_site_go.
      + rewrite Forall_forall in IH. done.
      + intros i. apply NVRel_app; [rewrite val_names_pm; apply NVRel_exact|apply others_nv].
    - intros K bs e IH. apply Forall2_app.
      + rewrite imap_fmap. apply Forall2_imap. intros h b. unfold compose. cbn [pm_binder fst snd].
        split_and!; try done; cbn [fst snd]; rewrite bs_names_but_pm; apply NVRel_exact.
      + apply Forall2_site_out; [|apply NVRel_nil|done]. rewrite bs_names_pm. apply NVRel_exact.
  Qed.

  Lemma sites_pm_elem e n' bd' o' :
    (n', bd', o') ∈ sites (pm_expr pm e) → ∃ n bd o, (n, bd, o) ∈ sites e ∧ n' = pm_name pm n ∧ bd' = pm_expr pm bd ∧ NVRel pm o' o.
  Proof.
    intros H. apply elem_of_list_lookup in H as (i & Hi). destruct (Forall2_lookup_l _ _ _ _ _ (proj1 sites_pm e) Hi)
      as ([[n bd] o] & Hs & (Hn & Hb & Ho)). exists n, bd, o. split_and!; try done. by apply elem_of_list_lookup_2 in Hs.
  Qed.

  Lemma MainScope_pm_fwd e : MainScope e → MainScope (pm_expr pm e).
  Proof.
    intros H n' bd' o' Hs. destruct (sites_pm_elem e n' bd' o' Hs) as (n & bd & o & Hs0 & -> & -> & Ho).
    pose proof (proj2 (proj1 sites_binders e n bd o Hs0)) as Hn.
    rewrite (NVRel_elem pm _ _ _ Ho) by (by rewrite sort_of_pm). rewrite pm_name_inv. by apply (H n bd o).
  Qed.

  Lemma Isolated_pm e FD i n :
    sort_of n ≠ 2 → Isolated e FD i n → Isolated (pm_expr pm e) (pm_funs pm FD) i (pm_name pm n).
  Proof.
    intros Hn [H1 H2]. split.
    - rewrite (NVRel_elem pm _ _ _ (proj1 (expr_names_nv pm) e)) by (by rewrite sort_of_pm). by rewrite pm_name_inv.
    - intros j fd' Hj Hne. unfold pm_funs in Hj. rewrite list_lookup_fmap in Hj.
      destruct (FD !! j) as [fd0|] eqn:Ej; simpl in Hj; [|done]. injection Hj as <-.
      rewrite (NVRel_elem pm _ _ _ (fundecl_names_nv pm fd0)) by (by rewrite sort_of_pm). rewrite pm_name_inv.
      by apply (H2 j).
  Qed.

  Lemma DeclScope_pm_fwd e FD : DeclScope e FD → DeclScope (pm_expr pm e) (pm_funs pm FD).
  Proof.
    intros H i fd' Hi. unfold pm_funs in Hi. rewrite list_lookup_fmap in Hi.
    destruct (FD !! i) as [fd|] eqn:E; simpl in Hi; [|done]. injection Hi as <-. destruct (H i fd E) as [Hq Hb].
    change (fd_scheme (pm_fd pm fd)) with (pm_scheme pm (fd_scheme fd)).
    change (fd_body (pm_fd pm fd)) with (pm_expr pm (fd_body fd)). split.
    - intros n' Hn'. rewrite quant_names_pm in Hn'. apply elem_of_list_fmap in Hn' as (n & -> & Hn).
      apply Isolated_pm; [by apply (quant_names_sort (fd_scheme fd))|by apply Hq].
    - intros n' bd' o' Hs. destruct (sites_pm_elem _ n' bd' o' Hs) as (n & bd & o & Hs0 & -> & -> & Ho).
      pose proof (proj2 (proj1 sites_binders _ n bd o Hs0)) as Hn. destruct (Hb n bd o Hs0) as (Hno & Hsch & Hiso).
      split_and!.
      + rewrite (NVRel_elem pm _ _ _ Ho) by (by rewrite sort_of_pm). by rewrite pm_name_inv.
      + rewrite scheme_names_pm, elem_of_pm_names, pm_name_inv. done.
      + by apply Isolated_pm.
  Qed.

  Theorem SinglyBoundAgainst_pm_fwd e FD Lb Rb :
    SinglyBoundAgainst e FD Lb Rb → SinglyBoundAgainst (pm_expr pm e) (pm_funs pm FD) (pa pm Lb) (pr pm Rb).
  Proof.
    intros (H1 & H2 & H3 & H4). split_and!.
    - rewrite sb_atoms_pm. apply (NoDup_fmap_2 (pa pm)); exact H1.
    - rewrite sb_regions_pm. apply (NoDup_fmap_2 (pr pm)); exact H2.
    - by apply MainScope_pm_fwd.
    - by apply DeclScope_pm_fwd.
  Qed.
End singly.

(** ** Adequacy (def:region-environment-adequacy) *)

Section adequacy.
  Context (pm : NamePerm) (DD : Decls).
  Local Notation pm' := (perm_inv pm).

  Lemma LocAdq_pm Θ l : LocAdq DD (pm_theta pm Θ) (pm_loc pm l) ↔ LocAdq DD Θ l.
  Proof.
    unfold LocAdq. change (pos_region (loc_pos (pm_loc pm l))) with (pr pm (pos_region (loc_pos l))).
    by rewrite lookup_pm_theta.
  Qed.

  Lemma LtyCoherent_pm Θ t : LtyCoherent DD (pm_theta pm Θ) (pm_lty pm t) ↔ LtyCoherent DD Θ t.
  Proof.
    unfold LtyCoherent. change (pos_region (loc_pos (lty_loc (pm_lty pm t)))) with (pr pm (pos_region (loc_pos (lty_loc t)))).
    change (pos_path (loc_pos (lty_loc (pm_lty pm t)))) with (pos_path (loc_pos (lty_loc t))).
    change (lty_ty (pm_lty pm t)) with (lty_ty t). by rewrite lookup_pm_theta.
  Qed.

  Lemma ValAdq_pm Θ v : ValAdq DD (pm_theta pm Θ) (pm_val pm v) ↔ ValAdq DD Θ v.
  Proof. destruct v; [done|]. apply LocAdq_pm. Qed.

  Lemma LtyAdq_pm Θ t : LtyAdq DD (pm_theta pm Θ) (pm_lty pm t) ↔ LtyAdq DD Θ t.
  Proof. unfold LtyAdq. change (lty_loc (pm_lty pm t)) with (pm_loc pm (lty_loc t)). by rewrite LocAdq_pm, LtyCoherent_pm. Qed.

  Lemma LeAdq_pm Θ le : LeAdq DD (pm_theta pm Θ) (pm_le pm le) ↔ LeAdq DD Θ le.
  Proof.
    destruct le; cbn [pm_le LeAdq]; rewrite ?LocAdq_pm, ?LtyAdq_pm; [|done..]. by rewrite lookup_pm_theta.
  Qed.

  Lemma ExprAdq_pm :
    (∀ e Θ, ExprAdq DD Θ e → ExprAdq DD (pm_theta pm Θ) (pm_expr pm e)) ∧
    (∀ p Θ, PatAdq DD Θ p → PatAdq DD (pm_theta pm Θ) (pm_pat pm p)).
  Proof.
    apply (Expr_mutind (λ e, ∀ Θ, ExprAdq DD Θ e → ExprAdq DD (pm_theta pm Θ) (pm_expr pm e))
                       (λ p, ∀ Θ, PatAdq DD Θ p → PatAdq DD (pm_theta pm Θ) (pm_pat pm p)));
      cbn [pm_expr pm_pat ExprAdq PatAdq].
    - intros v Θ H. by apply ValAdq_pm.
    - intros f locs args Θ [Hl Ha]. split; apply Forall_fmap; [eapply Forall_impl; [exact Hl|]|eapply Forall_impl; [exact Ha|]].
      + intros l H. by apply LocAdq_pm.
      + intros v H. by apply ValAdq_pm.
    - intros K l args Θ [Hl Ha]. split; [by apply LocAdq_pm|]. apply Forall_fmap. eapply Forall_impl; [exact Ha|].
      intros v H. by apply ValAdq_pm.
    - intros x t e1 e2 IH1 IH2 Θ (Ht & H1 & H2). split_and!; [by apply LtyAdq_pm|by apply IH1|by apply IH2].
    - intros l le e IH Θ (Hl & Hle & He). split_and!; [by apply LocAdq_pm|by apply LeAdq_pm|by apply IH].
    - intros R τ e IH Θ (HR & Hd & He). split_and!; [by rewrite lookup_pm_theta|done|].
      rewrite <-pm_theta_insert. by apply IH.
    - intros v pats IH Θ [Hv Hps]. split; [by apply ValAdq_pm|]. clear Hv.
      induction IH as [|p ps Hp _ IHps]; [done|]. destruct Hps as [Hp0 Hps]. cbn [List.map].
      split; [by apply Hp|by apply IHps].
    - intros K bs e IH Θ [Hbs He]. split; [|by apply IH]. apply Forall_fmap. eapply Forall_impl; [exact Hbs|].
      intros [x t] H. by apply LtyAdq_pm.
  Qed.

  Lemma elem_of_cenv_starts C p : p ∈ cenv_starts C ↔ ∃ l le, C !! l = Some le ∧ p ∈ le_starts le.
  Proof.
    unfold cenv_starts. rewrite elem_of_list_bind. split.
    - intros ([l le] & Hp & Hl). apply elem_of_map_to_list in Hl. by exists l, le.
    - intros (l & le & Hl & Hp). exists (l, le). split; [done|]. by apply elem_of_map_to_list.
  Qed.

  Lemma le_starts_pm le : le_starts (pm_le pm le) = (λ p : Region * Ty, (pr pm p.1, p.2)) <$> le_starts le.
  Proof. by destruct le. Qed.

  Lemma le_ltys_pm le : le_ltys (pm_le pm le) = pm_lty pm <$> le_ltys le.
  Proof. by destruct le. Qed.

  Lemma scheme_pairs_pm ts : scheme_pairs (pm_scheme pm ts) = (λ p : Region * Ty, (pr pm p.1, p.2)) <$> scheme_pairs ts.
  Proof.
    unfold scheme_pairs, pm_scheme. cbn [sch_args sch_res]. rewrite fmap_cons. f_equal.
    rewrite <-!list_fmap_compose. by apply list_fmap_ext.
  Qed.

  (** The occurrence predicate of the frame, read back. *)
  Lemma frame_occ_pm G Ω res e S M FD b R :
    af_occ (judg_frame (pm_tyctx pm G) (pm_alctx pm Ω) (pm_lty pm <$> res) e (pm_store pm S) (pm_menv pm M)
      (pm_funs pm FD) b) (pr pm R) →
    af_occ (judg_frame G Ω res e S M FD b) R.
  Proof.
    cbn [af_occ judg_frame]. change (NRegion (pr pm R)) with (pm_name pm (NRegion R)).
    intros [H|[(t & Ht & H)|[H|[H|(fd & Hfd & H)]]]].
    - left. by rewrite StaticOcc_pm, pm_name_inv in H.
    - right; left. apply fmap_Some in Ht as (t0 & Ht0 & ->). exists t0. split; [done|].
      by rewrite lty_names_pm, elem_of_pm_names, pm_name_inv in H.
    - right; right; left. by rewrite store_names_pm, elem_of_pm_names, pm_name_inv in H.
    - right; right; right; left. by rewrite elem_of_menv_names_pm, pm_name_inv in H.
    - right; right; right; right. unfold pm_funs in Hfd. apply elem_of_list_fmap in Hfd as (fd0 & -> & Hfd0).
      exists fd0. split; [done|]. change (fd_scheme (pm_fd pm fd0)) with (pm_scheme pm (fd_scheme fd0)) in H.
      by rewrite scheme_names_pm, elem_of_pm_names, pm_name_inv in H.
  Qed.

  Theorem Adequate_frame_pm_fwd Θ G Ω res e S M FD b :
    Adequate DD Θ (judg_frame G Ω res e S M FD b) →
    Adequate DD (pm_theta pm Θ)
      (judg_frame (pm_tyctx pm G) (pm_alctx pm Ω) (pm_lty pm <$> res) (pm_expr pm <$> e) (pm_store pm S)
        (pm_menv pm M) (pm_funs pm FD) (pm_boot pm <$> b)).
  Proof.
    intros (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10). split_and!.
    - pull_reg pm. intros R HR. rewrite lookup_pm_theta. apply H1. by eapply frame_occ_pm.
    - cbn [af_boot judg_frame]. intros b' Hb'. apply fmap_Some in Hb' as (b0 & Hb0 & ->).
      change (b_reg (pm_boot pm b0)) with (pr pm (b_reg b0)). rewrite lookup_pm_theta. exact (H2 b0 Hb0).
    - cbn [af_subjects judg_frame] in H3 |- *. destruct e as [e0|]; simpl in H3 |- *; [|constructor].
      rewrite Forall_singleton in H3 |- *. by apply (proj1 ExprAdq_pm).
    - cbn [af_funs judg_frame] in H4 |- *. unfold pm_funs. apply Forall_fmap. eapply Forall_impl; [exact H4|].
      intros fd Hfd. unfold compose. change (fd_body (pm_fd pm fd)) with (pm_expr pm (fd_body fd)). by apply (proj1 ExprAdq_pm).
    - cbn [af_starts judg_frame] in H5 |- *. intros R τ HR. change (tc_C (pm_tyctx pm G)) with (pm_cenv pm (tc_C G)) in HR.
      apply elem_of_cenv_starts in HR as (l & le & Hl & Hp). rewrite lookup_pm_cenv' in Hl.
      apply fmap_Some in Hl as (le0 & Hl0 & ->). rewrite le_starts_pm in Hp.
      apply elem_of_list_fmap in Hp as ([R0 τ0] & [= -> ->] & Hp0). cbn [fst snd]. rewrite lookup_pm_theta.
      apply H5. apply elem_of_cenv_starts. by exists (pm_loc pm' l), le0.
    - cbn [af_funs judg_frame] in H6 |- *. intros fd p Hfd Hp. unfold pm_funs in Hfd.
      apply elem_of_list_fmap in Hfd as (fd0 & -> & Hfd0). change (fd_scheme (pm_fd pm fd0)) with (pm_scheme pm (fd_scheme fd0)) in Hp.
      rewrite scheme_pairs_pm in Hp. apply elem_of_list_fmap in Hp as ([R0 τ0] & -> & Hp0). cbn [fst snd].
      rewrite lookup_pm_theta. exact (H6 fd0 (R0, τ0) Hfd0 Hp0).
    - cbn [af_boot judg_frame] in H7 |- *. intros b' Hb'. apply fmap_Some in Hb' as (b0 & Hb0 & ->).
      change (b_reg (pm_boot pm b0)) with (pr pm (b_reg b0)). change (b_ty (pm_boot pm b0)) with (b_ty b0).
      rewrite lookup_pm_theta. exact (H7 b0 Hb0).
    - intros t Ht. cbn [af_ltys judg_frame] in Ht.
      destruct Ht as [(x & Hx)|[(l & le & Hl & Ht)|Ht]].
      + change (tc_G (pm_tyctx pm G)) with (pm_tenv pm (tc_G G)) in Hx. rewrite lookup_pm_tenv' in Hx.
        apply fmap_Some in Hx as (t0 & Hx0 & ->). apply LtyCoherent_pm, H8. cbn [af_ltys judg_frame]. left. eauto.
      + change (tc_C (pm_tyctx pm G)) with (pm_cenv pm (tc_C G)) in Hl. rewrite lookup_pm_cenv' in Hl.
        apply fmap_Some in Hl as (le0 & Hl0 & ->). rewrite le_ltys_pm in Ht.
        apply elem_of_list_fmap in Ht as (t0 & -> & Ht0). apply LtyCoherent_pm, H8. cbn [af_ltys judg_frame].
        right; left. eauto.
      + apply fmap_Some in Ht as (t0 & Ht0 & ->). apply LtyCoherent_pm, H8. cbn [af_ltys judg_frame]. by right; right.
    - pull_reg pm. intros R HR. rewrite lookup_pm_theta. apply H9. by eapply frame_occ_pm.
    - cbn [af_boot judg_frame] in H10 |- *. intros b' Hb'. apply fmap_Some in Hb' as (b0 & Hb0 & ->). exact (H10 b0 Hb0).
  Qed.
End adequacy.

(** ** Discharge, formation, the invariant *)

Section cfg_fwd.
  Context (pm : NamePerm) (DD : Decls) (Θ : Theta).
  Local Notation pm' := (perm_inv pm).
  Local Notation Θ' := (pm_theta pm Θ).

  Lemma Discharged_pm_fwd N Nf Uf : Discharged N Nf Uf → Discharged (pm_locset pm N) (pm_locset pm Nf) (pm_locset pm Uf).
  Proof.
    intros [Hd Hu]. split.
    - apply set_eq. intros l. rewrite elem_of_intersection, !elem_of_pm_locset. split; [|by rewrite elem_of_empty].
      intros Hl. assert (Hin : pm_loc pm' l ∈ N ∩ Nf) by set_solver. rewrite Hd in Hin. by apply elem_of_empty in Hin.
    - pull_loc pm. intros l Hl. rewrite pm_locset_bij in Hl. exact (Hu l Hl).
  Qed.

  Lemma DischargedOutright_pm_fwd j : DischargedOutright j → DischargedOutright (pm_ej pm j).
  Proof. destruct j. unfold DischargedOutright. cbn. apply Discharged_pm_fwd. Qed.

  Lemma CfgFormation_pm_fwd M A A' :
    CfgFormation DD Θ M A A' → CfgFormation DD Θ' (pm_menv pm M) (pm_aenv pm A) (pm_aenv pm A').
  Proof.
    intros (H1 & H2 & H3 & H4). split_and!.
    - by apply MKeysTyped_pm_fwd.
    - by apply MAtomsUnique_pm_fwd.
    - by apply AOfSort_pm_fwd.
    - by apply AOfSort_pm_fwd.
  Qed.

  Theorem WfInv_pm_fwd FD b G Ω M S e :
    WfInv DD FD b Θ G Ω M S e →
    WfInv DD (pm_funs pm FD) (pm_boot pm b) Θ' (pm_tyctx pm G) (pm_alctx pm Ω) (pm_menv pm M) (pm_store pm S) (pm_expr pm e).
  Proof.
    intros (H1 & H2 & H3 & H4). split_and!.
    - by apply WLog_AllocPos_pm.
    - done.
    - exact (StoreWF_pm_fwd pm DD Θ (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) M S H3).
    - exact (Adequate_frame_pm_fwd pm DD Θ G Ω None (Some e) S M FD (Some b) H4).
  Qed.

  (** def:cfgwf at the witness: the image of a witness is a witness for the
      image configuration. No hypothesis on [π]. *)
  Theorem CfgWFAt_pm_fwd FD b S M e τ t G Ω l Ω' :
    CfgWFAt DD FD b Θ S M e τ t G Ω l Ω' →
    CfgWFAt DD (pm_funs pm FD) (pm_boot pm b) Θ' (pm_store pm S) (pm_menv pm M) (pm_expr pm e) τ
      (pm_tree pm t) (pm_tyctx pm G) (pm_alctx pm Ω) (pm_loc pm l) (pm_alctx pm Ω').
  Proof.
    intros (HG & Hv & Hc & Hd & Hsb & Hgr & Hinv & Hboot & Hf). split_and!.
    - cbn [pm_tyctx tc_G]. rewrite HG. apply pm_tenv_empty.
    - by apply TValid_pm.
    - by rewrite tconcl_pm, Hc.
    - exact (DischargedOutright_pm_fwd _ Hd).
    - exact (SinglyBoundAgainst_pm_fwd pm e FD (b_atom b) (b_reg b) Hsb).
    - exact (Grounded_pm_fwd pm G Ω M e FD Hgr).
    - by apply WfInv_pm_fwd.
    - exact (proj2 (MDef_pm pm DD Θ M (loc_root (b_atom b) (b_reg b))) Hboot).
    - exact (CfgFormation_pm_fwd M (ac_A Ω) (ac_A Ω') Hf).
  Qed.
End cfg_fwd.

Section cfg.
  Context (pm : NamePerm) (DD : Decls) (Θ : Theta).
  Local Notation pm' := (perm_inv pm).
  Local Notation Θ' := (pm_theta pm Θ).

  (** The converse at an arbitrary witness of the permuted configuration: its
      inverse image is a witness for the original. *)
  Theorem CfgWFAt_pm_bwd FD b S M e τ t' G' Ω1 l' Ω2 :
    CfgWFAt DD (pm_funs pm FD) (pm_boot pm b) Θ' (pm_store pm S) (pm_menv pm M) (pm_expr pm e) τ t' G' Ω1 l' Ω2 →
    CfgWFAt DD FD b Θ S M e τ (pm_tree pm' t') (pm_tyctx pm' G') (pm_alctx pm' Ω1) (pm_loc pm' l') (pm_alctx pm' Ω2).
  Proof.
    intros H. apply (CfgWFAt_pm_fwd pm') in H.
    by rewrite pm_funs_inv, pm_boot_inv, pm_theta_inv, pm_store_inv, pm_menv_inv, pm_expr_inv in H.
  Qed.

  Lemma funs_typed_pm FD :
    (∀ fd, fd ∈ FD → Typing DD FD (JFun (MkFJ Θ fd))) ↔
    (∀ fd, fd ∈ pm_funs pm FD → Typing DD (pm_funs pm FD) (JFun (MkFJ Θ' fd))).
  Proof.
    split.
    - intros H fd' Hfd'. unfold pm_funs in Hfd'. apply elem_of_list_fmap in Hfd' as (fd & -> & Hfd).
      change (JFun (MkFJ Θ' (pm_fd pm fd))) with (pm_judg pm (JFun (MkFJ Θ fd))). rewrite <-Typing_pm_iff. by apply H.
    - intros H fd Hfd. rewrite (Typing_pm_iff pm). apply H. unfold pm_funs. by apply elem_of_list_fmap_1.
  Qed.

  (** thm:equivariance, item 2: [⊢ ⟨Θ;S;M;e⟩ : τ] at [b] iff
      [⊢ ⟨πΘ;πS;πM;πe⟩ : τ] at [πb], at the declarations [π FD]. *)
  Theorem CfgWF_pm FD b S M e τ :
    CfgWF DD FD b Θ S M e τ ↔
    CfgWF DD (pm_funs pm FD) (pm_boot pm b) Θ' (pm_store pm S) (pm_menv pm M) (pm_expr pm e) τ.
  Proof.
    unfold CfgWF. rewrite funs_typed_pm. split.
    - intros (Hd & Hf & t & G & Ω & l & Ω' & H). split_and!; [done|done|].
      exists (pm_tree pm t), (pm_tyctx pm G), (pm_alctx pm Ω), (pm_loc pm l), (pm_alctx pm Ω'). by apply CfgWFAt_pm_fwd.
    - intros (Hd & Hf & t' & G' & Ω1 & l' & Ω2 & H). split_and!; [done|done|].
      exists (pm_tree pm' t'), (pm_tyctx pm' G'), (pm_alctx pm' Ω1), (pm_loc pm' l'), (pm_alctx pm' Ω2).
      by apply CfgWFAt_pm_bwd.
  Qed.
End cfg.

(** thm:equivariance, item 2, bundled: the witness-level transport, its
    converse at any witness, and the equivalence. *)
Theorem thm_equivariance_cfgwf pm DD FD Θ b S M e τ :
  (∀ t G Ω l Ω', CfgWFAt DD FD b Θ S M e τ t G Ω l Ω' →
     CfgWFAt DD (pm_funs pm FD) (pm_boot pm b) (pm_theta pm Θ) (pm_store pm S) (pm_menv pm M) (pm_expr pm e) τ
       (pm_tree pm t) (pm_tyctx pm G) (pm_alctx pm Ω) (pm_loc pm l) (pm_alctx pm Ω')) ∧
  (∀ t' G' Ω1 l' Ω2,
     CfgWFAt DD (pm_funs pm FD) (pm_boot pm b) (pm_theta pm Θ) (pm_store pm S) (pm_menv pm M) (pm_expr pm e) τ
       t' G' Ω1 l' Ω2 →
     CfgWFAt DD FD b Θ S M e τ (pm_tree (perm_inv pm) t') (pm_tyctx (perm_inv pm) G') (pm_alctx (perm_inv pm) Ω1)
       (pm_loc (perm_inv pm) l') (pm_alctx (perm_inv pm) Ω2)) ∧
  (CfgWF DD FD b Θ S M e τ ↔
     CfgWF DD (pm_funs pm FD) (pm_boot pm b) (pm_theta pm Θ) (pm_store pm S) (pm_menv pm M) (pm_expr pm e) τ).
Proof.
  split_and!.
  - intros. by apply CfgWFAt_pm_fwd.
  - intros. by apply CfgWFAt_pm_bwd.
  - apply CfgWF_pm.
Qed.
