(** * Program admission: results

    - [Θ_{P;b}]:
      - [BRel_pairs]: the listing is exact;
      - [program_theta_defined]: [Θ_{P;b}] is defined exactly at
        consistent annotations;
      - [program_theta_lookup]: its lookup is [ℬ(P;b)];
      - [IsProgTheta_unique], [IsProgTheta_consistent]: at most one
        environment reads [ℬ(P;b)], and one exists only when it is
        single-valued;
      - [program_theta_dom]: the exact domain;
      - [program_theta_boot]: the bootstrap lookup.
    - Declared annotations: [AnnDeclared_iff] (the structural predicate is
      the listed one) and decidability.
    - Binding sites:
      - [sites_partition]: a site's outside list is every occurrence of the
        term outside the binder's body, the binding occurrence excepted;
      - [binders_sites]: every atom or region binder has its site.
    - [SinglyBound_ScopeDisc_main], [SinglyBound_ScopeDisc_body]: the global
      condition gives the local [ScopeDisc] ([SoCal.Prepare]) for the main
      expression and for every body. The converse fails
      ([SoCal.Examples.Admission]).
    - Admission:
      - [admitted_inv]: the components and the derivation's premises at
        [b];
      - [admitted_typing]: the inductive program judgment;
      - [admitted_fun_domain]: each declaration's lookup, scheme form and
        distinct parameters and atoms, and [vec_subst]'s definedness at the
        right arity.
    - Initialization foundations ([init_*]): the bootstrap binding and its
      cursor type, atom uniqueness, [MWF], the allocated positions, and the
      empty store. These are not lem:initial-cfgwf. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Resolve Results.Resolve StoreView Deriv Typing Results.Typing
  Rename Subst Results.Subst Prepare Dynamic Admission.

(** ** The program region typing environment *)

Lemma elem_of_scheme_pairs ts p :
  p ∈ scheme_pairs ts ↔ lty_pair (sch_res ts) = p ∨ ∃ a, a ∈ sch_args ts ∧ lty_pair a = p.
Proof.
  unfold scheme_pairs. rewrite elem_of_cons, elem_of_list_fmap. split.
  - intros [->|(a & -> & Ha)]; [by left|right; by exists a].
  - intros [<-|(a & Ha & <-)]; [by left|right; by exists a].
Qed.

Theorem BRel_pairs P b R τ : BRel P b R τ ↔ (R, τ) ∈ b_pairs P b.
Proof.
  unfold BRel, b_pairs. rewrite elem_of_app, elem_of_list_singleton, elem_of_list_join. split.
  - intros [(fd & Hfd & Hp)|[(fd & a & Hfd & Ha & Hp)|Hb]]; [left..|by right].
    + exists (scheme_pairs (fd_scheme fd)). split; [apply elem_of_scheme_pairs; by left|].
      apply elem_of_list_fmap. by exists fd.
    + exists (scheme_pairs (fd_scheme fd)). split; [apply elem_of_scheme_pairs; right; by exists a|].
      apply elem_of_list_fmap. by exists fd.
  - intros [(l & Hp & Hl)|Hb]; [|by right; right].
    apply elem_of_list_fmap in Hl as (fd & -> & Hfd). apply elem_of_scheme_pairs in Hp as [Hp|(a & Ha & Hp)].
    + left. by exists fd.
    + right; left. by exists fd, a.
Qed.

(** Under the scheme form T-FunctionDef asks, a scheme's argument and
    result regions are its quantified regions, at their roots. *)
Lemma scheme_pairs_quant ts p : SchemeForm ts → p ∈ scheme_pairs ts → p.1 ∈ (sch_quant ts).*2.
Proof.
  intros (_ & Hargs & (q & Hq & Hres)) Hp. apply elem_of_scheme_pairs in Hp as [<-|(a & Ha & <-)].
  - unfold lty_pair. simpl. rewrite Hres. simpl. apply elem_of_list_fmap. exists q. split; [done|].
    by eapply elem_of_list_lookup_2.
  - apply elem_of_list_lookup in Ha as [i Hi]. destruct (Hargs i a Hi) as (q' & Hq' & Hl).
    unfold lty_pair. simpl. rewrite Hl. simpl. apply elem_of_list_fmap. exists q'. split; [done|].
    by eapply elem_of_list_lookup_2.
Qed.

Theorem Consistent_iff P b : Consistent P b ↔ PairsConsistent (b_pairs P b).
Proof.
  unfold Consistent, PairsConsistent. rewrite Forall_forall. setoid_rewrite Forall_forall. split.
  - intros H [R1 τ1] H1 [R2 τ2] H2. simpl. intros ->. apply (H R2); by apply BRel_pairs.
  - intros H R τ1 τ2 H1 H2. apply BRel_pairs in H1, H2. by apply (H _ H1 _ H2).
Qed.

#[global] Instance Consistent_dec P b : Decision (Consistent P b).
Proof. destruct (decide (PairsConsistent (b_pairs P b))) as [H|H]; [left|right]; by rewrite Consistent_iff. Defined.

(** At a single-valued listing, [list_to_map] reads it exactly, whatever the
    order of repeated pairs. *)
Lemma list_to_map_consistent (l : list (Region * Ty)) R τ :
  PairsConsistent l → (list_to_map l : Theta) !! R = Some τ ↔ (R, τ) ∈ l.
Proof.
  unfold PairsConsistent. induction l as [|[R1 τ1] l IH]; intros Hc; simpl.
  { rewrite lookup_empty. split; [done|]. by intros ?%not_elem_of_nil. }
  apply Forall_cons in Hc as [Hc1 Hc]. apply Forall_cons in Hc1 as [_ Hc1].
  assert (Hc' : Forall (λ p1, Forall (λ p2, p1.1 = p2.1 → p1.2 = p2.2) l) l).
  { eapply Forall_impl; [exact Hc|]. intros p Hp. by apply Forall_cons in Hp as [_ Hp]. }
  rewrite elem_of_cons. destruct (decide (R1 = R)) as [<-|Hne].
  - rewrite lookup_insert. split.
    + intros [= <-]. by left.
    + intros [[= <-]|Hin]; [done|]. rewrite Forall_forall in Hc1. f_equal. exact (Hc1 (R1, τ) Hin eq_refl).
  - rewrite lookup_insert_ne by done. rewrite IH by done. split; [by right|]. intros [[= -> _]|?]; [done|done].
Qed.

Theorem program_theta_spec P b Θ :
  program_theta P b = Some Θ ↔ Consistent P b ∧ Θ = list_to_map (b_pairs P b).
Proof.
  unfold program_theta. rewrite Consistent_iff. destruct (decide _) as [H|H]; split.
  - intros [= <-]. done.
  - by intros [_ ->].
  - done.
  - by intros [? _].
Qed.

Theorem program_theta_defined P b : is_Some (program_theta P b) ↔ Consistent P b.
Proof.
  split.
  - intros [Θ HΘ]. by apply program_theta_spec in HΘ as [? _].
  - intros H. exists (list_to_map (b_pairs P b)). by apply program_theta_spec.
Qed.

Theorem program_theta_lookup P b Θ : program_theta P b = Some Θ → IsProgTheta P b Θ.
Proof.
  intros (Hc & ->)%program_theta_spec R τ. rewrite BRel_pairs. apply list_to_map_consistent.
  by apply Consistent_iff.
Qed.

Theorem IsProgTheta_consistent P b Θ : IsProgTheta P b Θ → Consistent P b.
Proof. intros H R τ1 τ2 H1 H2. apply H in H1, H2. congruence. Qed.

Theorem IsProgTheta_unique P b Θ1 Θ2 : IsProgTheta P b Θ1 → IsProgTheta P b Θ2 → Θ1 = Θ2.
Proof.
  intros H1 H2. apply map_eq. intros R. destruct (Θ1 !! R) as [τ|] eqn:E1.
  - symmetry. apply H2, H1, E1.
  - destruct (Θ2 !! R) as [τ|] eqn:E2; [|done]. apply H2, H1 in E2. congruence.
Qed.

Corollary IsProgTheta_exists P b : (∃ Θ, IsProgTheta P b Θ) ↔ Consistent P b.
Proof.
  split; [intros [Θ H]; by eapply IsProgTheta_consistent|].
  intros H. destruct (proj2 (program_theta_defined P b) H) as [Θ HΘ]. exists Θ. by apply program_theta_lookup.
Qed.

Corollary program_theta_unique P b Θ Θ' : program_theta P b = Some Θ → IsProgTheta P b Θ' → Θ' = Θ.
Proof. intros H H'. apply (IsProgTheta_unique P b); [done|by apply program_theta_lookup]. Qed.

Theorem program_theta_dom P b Θ : program_theta P b = Some Θ → ∀ R, R ∈ dom Θ ↔ ∃ τ, BRel P b R τ.
Proof.
  intros H R. rewrite elem_of_dom. split.
  - intros [τ Hτ]. exists τ. by apply (program_theta_lookup _ _ _ H).
  - intros [τ Hτ]. exists τ. by apply (program_theta_lookup _ _ _ H).
Qed.

Theorem program_theta_boot P b Θ : program_theta P b = Some Θ → Θ !! b_reg b = Some (b_ty b).
Proof. intros H. apply (program_theta_lookup _ _ _ H). by right; right. Qed.

(** ** Declared annotations *)

Section declared.
  Context (DD : Decls).

  Theorem AnnDeclared_iff e : AnnDeclared DD e ↔ Forall (Declared DD) (ann_tys e).
  Proof.
    induction e using Expr_ind' with (Q := λ p, PatAnnDeclared DD p ↔ Forall (Declared DD) (pat_ann_tys p));
      simpl; try (split; [constructor|done]).
    - by rewrite Forall_app, IHe1, IHe2.
    - rewrite Forall_app, IHe. destruct le; simpl; try (rewrite Forall_nil; tauto).
      rewrite Forall_singleton. done.
    - by rewrite Forall_cons, IHe.
    - induction H as [|p pats Hp _ IH]; simpl; [split; [constructor|done]|].
      by rewrite Forall_app, Hp, IH.
    - done.
  Qed.

  #[global] Instance AnnDeclared_dec e : Decision (AnnDeclared DD e).
  Proof. destruct (decide (Forall (Declared DD) (ann_tys e))) as [H|H]; [left|right]; by rewrite AnnDeclared_iff. Defined.

  #[global] Instance SchemeDeclared_dec ts : Decision (SchemeDeclared DD ts).
  Proof. unfold SchemeDeclared. apply _. Defined.
End declared.

#[global] Instance DeclaredAnn_dec P b : Decision (DeclaredAnn P b).
Proof. unfold DeclaredAnn. apply _. Defined.

(** ** Binding sites *)

Lemma elem_of_ar n l : n ∈ ar l ↔ n ∈ l ∧ sort_of n ≠ 2.
Proof. unfold ar. rewrite elem_of_list_filter. tauto. Qed.

Lemma elem_of_site_out pre post s (l : list Site) : s ∈ site_out pre post <$> l ↔ ∃ s', s' ∈ l ∧ s = site_out pre post s'.
Proof. rewrite elem_of_list_fmap. firstorder. Qed.

Lemma elem_of_site_go f pre i ps s :
  s ∈ site_go f pre i ps ↔ ∃ k p s', ps !! k = Some p ∧ s' ∈ f p ∧ s = site_out (pre (i + k)) [] s'.
Proof.
  revert i. induction ps as [|p ps IH]; intros i; simpl.
  { split; [by intros ?%not_elem_of_nil|]. intros (k & p & s' & Hk & _). done. }
  rewrite elem_of_app, elem_of_site_out, IH. split.
  - intros [(s' & Hs' & ->)|(k & p' & s' & Hk & Hs' & ->)].
    + exists 0, p, s'. rewrite Nat.add_0_r. done.
    + exists (Datatypes.S k), p', s'. rewrite <-Nat.add_assoc. done.
  - intros ([|k] & p' & s' & Hk & Hs' & ->); simpl in Hk.
    + injection Hk as <-. left. exists s'. by rewrite Nat.add_0_r.
    + right. exists k, p', s'. by rewrite <-Nat.add_assoc.
Qed.

Lemma elem_of_sites_case v pats s :
  s ∈ sites (ECase v pats) ↔
  ∃ k p s', pats !! k = Some p ∧ s' ∈ pat_sites p ∧ s = site_out (val_names v ++ others pats k) [] s'.
Proof. simpl. by rewrite elem_of_site_go. Qed.

Lemma elem_of_pat_sites K bs e0 s :
  s ∈ pat_sites (PClause K bs e0) ↔
  (∃ h b, bs !! h = Some b ∧ s = (NAtom (loc_atom (lty_loc b.2)), e0, bs_names_but bs h)) ∨
  (∃ s', s' ∈ sites e0 ∧ s = site_out (bs_names bs) [] s').
Proof.
  simpl. rewrite elem_of_app, elem_of_lookup_imap, elem_of_site_out. split.
  - intros [(h & b & -> & Hb)|H]; [left; by exists h, b|by right].
  - intros [(h & b & Hb & ->)|H]; [left; by exists h, b|by right].
Qed.

(** *** The partition *)

Lemma Permutation_mjoin {A} (l1 l2 : list (list A)) : l1 ≡ₚ l2 → mjoin l1 ≡ₚ mjoin l2.
Proof.
  induction 1 as [|x l1 l2 _ IH|x y l|l1 l2 l3 _ IH1 _ IH2]; simpl; try done.
  - by rewrite IH.
  - rewrite !app_assoc. apply Permutation_app_tail, Permutation_app_comm.
  - by rewrite IH1, IH2.
Qed.

Lemma others_perm pats k p : pats !! k = Some p → mjoin (List.map pat_names pats) ≡ₚ pat_names p ++ others pats k.
Proof.
  intros Hk. unfold others. rewrite (Permutation_mjoin _ _ (Permutation_map pat_names (delete_Permutation pats k p Hk))).
  done.
Qed.

Lemma bs_names_cons b bs : bs_names (b :: bs) = (NVar b.1 :: lty_names b.2) ++ bs_names bs.
Proof. done. Qed.

Lemma bs_names_but_perm bs h b :
  bs !! h = Some b → bs_names bs ≡ₚ NAtom (loc_atom (lty_loc b.2)) :: bs_names_but bs h.
Proof.
  revert h. induction bs as [|b' bs IH]; intros [|h] Hb; simpl in Hb; try done.
  - injection Hb as <-. rewrite bs_names_cons. simpl. apply perm_swap.
  - rewrite bs_names_cons. rewrite (IH h Hb). solve_Permutation.
Qed.

Lemma pat_names_clause K bs e0 : pat_names (PClause K bs e0) = bs_names bs ++ expr_names e0.
Proof. done. Qed.

(** A site's outside list holds exactly the term's other occurrences: every
    occurrence of a name in [e] is the binding one, one in the body, or one
    outside the body listed. *)
Theorem sites_partition e n bd o : (n, bd, o) ∈ sites e → expr_names e ≡ₚ n :: o ++ expr_names bd.
Proof.
  revert n bd o.
  induction e using Expr_ind' with
    (Q := λ p, ∀ n bd o, (n, bd, o) ∈ pat_sites p → pat_names p ≡ₚ n :: o ++ expr_names bd);
    intros n bd o Hs; simpl in *; try by apply not_elem_of_nil in Hs.
  - apply elem_of_app in Hs as [Hs|Hs]; apply elem_of_site_out in Hs as ([[n' bd'] o'] & Hs & [= -> -> ->]).
    + rewrite (IHe1 _ _ _ Hs). simpl. solve_Permutation.
    + rewrite (IHe2 _ _ _ Hs). simpl. solve_Permutation.
  - apply elem_of_cons in Hs as [[= -> -> ->]|Hs].
    + simpl. solve_Permutation.
    + apply elem_of_site_out in Hs as ([[n' bd'] o'] & Hs & [= -> -> ->]).
      rewrite (IHe _ _ _ Hs). simpl. solve_Permutation.
  - apply elem_of_cons in Hs as [[= -> -> ->]|Hs]; [done|].
    apply elem_of_site_out in Hs as ([[n' bd'] o'] & Hs & [= -> -> ->]).
    rewrite (IHe _ _ _ Hs). simpl. rewrite app_nil_r. solve_Permutation.
  - apply elem_of_site_go in Hs as (k & p & [[n' bd'] o'] & Hk & Hs & [= -> -> ->]). simpl.
    rewrite (others_perm _ _ _ Hk). rewrite Forall_lookup in H. rewrite (H _ _ Hk _ _ _ Hs).
    rewrite app_nil_r. solve_Permutation.
  - fold (bs_names bs). apply (elem_of_pat_sites K bs e) in Hs as [(h & b & Hb & [= -> -> ->])|([[n' bd'] o'] & Hs & [= -> -> ->])].
    + by rewrite (bs_names_but_perm _ _ _ Hb).
    + rewrite (IHe _ _ _ Hs). simpl. rewrite app_nil_r. solve_Permutation.
Qed.

(** Every atom or region binder of [e] has its site. *)
Theorem binders_sites e n : n ∈ expr_binders e → sort_of n ≠ 2 → ∃ bd o, (n, bd, o) ∈ sites e.
Proof.
  revert n.
  induction e using Expr_ind' with
    (Q := λ p, ∀ n, n ∈ pat_binders_names p → sort_of n ≠ 2 → ∃ bd o, (n, bd, o) ∈ pat_sites p);
    intros n Hn Hs; simpl in *; try by apply not_elem_of_nil in Hn.
  - apply elem_of_cons in Hn as [->|Hn]; [done|]. apply elem_of_app in Hn as [Hn|Hn].
    + destruct (IHe1 n Hn Hs) as (bd & o & H). eexists _, _. apply elem_of_app. left.
      apply elem_of_site_out. eexists. split; [exact H|done].
    + destruct (IHe2 n Hn Hs) as (bd & o & H). eexists _, _. apply elem_of_app. right.
      apply elem_of_site_out. eexists. split; [exact H|done].
  - apply elem_of_cons in Hn as [->|Hn]; [eexists _, _; by left|].
    destruct (IHe n Hn Hs) as (bd & o & H). eexists _, _. right. apply elem_of_site_out. eexists. split; [exact H|done].
  - apply elem_of_cons in Hn as [->|Hn]; [eexists _, _; by left|].
    destruct (IHe n Hn Hs) as (bd & o & H). eexists _, _. right. apply elem_of_site_out. eexists. split; [exact H|done].
  - apply elem_of_list_join in Hn as (l & Hn & Hl). apply elem_of_list_In, in_map_iff in Hl as (p & <- & Hp).
    apply elem_of_list_In, elem_of_list_lookup in Hp as [k Hk]. rewrite Forall_lookup in H.
    destruct (H _ _ Hk n Hn Hs) as (bd & o & Hps). eexists _, _. apply elem_of_site_go.
    eexists k, p, _. split_and!; [done|exact Hps|done].
  - apply elem_of_app in Hn as [Hn|Hn].
    + apply elem_of_list_join in Hn as (l & Hn & Hl). apply elem_of_list_fmap in Hl as (b & -> & Hb).
      apply elem_of_list_lookup in Hb as [h Hh].
      apply elem_of_cons in Hn as [->|Hn]; [done|]. apply elem_of_list_singleton in Hn as ->.
      eexists _, _. apply (elem_of_pat_sites K bs e). left. by exists h, b.
    + destruct (IHe n Hn Hs) as (bd & o & H). eexists _, _. apply (elem_of_pat_sites K bs e). right.
      eexists. split; [exact H|done].
Qed.

(** The main scope condition, listed and decidable. *)
Lemma MainScope_iff e : MainScope e ↔ Forall (λ s : Site, s.1.1 ∉ s.2) (sites e).
Proof.
  rewrite Forall_forall. split.
  - intros H [[n bd] o] Hs. by apply (H n bd o).
  - intros H n bd o Hs. apply (H _ Hs).
Qed.

#[global] Instance MainScope_dec e : Decision (MainScope e).
Proof. destruct (decide (Forall (λ s : Site, s.1.1 ∉ s.2) (sites e))) as [H|H]; [left|right]; by rewrite MainScope_iff. Defined.

(** The declaration scope condition, listed and decidable. *)
Definition IsolatedL (e : Expr) (FD : list FunDecl) (i : nat) (n : Name) : Prop :=
  n ∉ expr_names e ∧ Forall (λ jf : nat * FunDecl, jf.1 = i ∨ n ∉ fundecl_names jf.2) (imap (λ j fd, (j, fd)) FD).

Definition DeclScopeL (e : Expr) (FD : list FunDecl) : Prop :=
  Forall (λ ifd : nat * FunDecl,
    Forall (IsolatedL e FD ifd.1) (quant_names (fd_scheme ifd.2)) ∧
    Forall (λ s : Site, s.1.1 ∉ s.2 ∧ s.1.1 ∉ scheme_names (fd_scheme ifd.2) ∧ IsolatedL e FD ifd.1 s.1.1)
      (sites (fd_body ifd.2))) (imap (λ j fd, (j, fd)) FD).

Lemma elem_of_imap_pair (FD : list FunDecl) jf : jf ∈ imap (λ j fd, (j, fd)) FD ↔ FD !! jf.1 = Some jf.2.
Proof.
  rewrite elem_of_lookup_imap. split.
  - by intros (j & fd & -> & H).
  - destruct jf as [j fd]. intros H. by exists j, fd.
Qed.

Lemma Isolated_iff e FD i n : Isolated e FD i n ↔ IsolatedL e FD i n.
Proof.
  unfold Isolated, IsolatedL. rewrite Forall_forall. split.
  - intros [H1 H2]. split; [done|]. intros [j fd'] Hj%elem_of_imap_pair. simpl in *.
    destruct (decide (j = i)); [by left|right]. by apply (H2 j fd').
  - intros [H1 H2]. split; [done|]. intros j fd' Hj Hne. destruct (H2 (j, fd')) as [?|?]; [by apply elem_of_imap_pair|done|done].
Qed.

Lemma DeclScope_iff e FD : DeclScope e FD ↔ DeclScopeL e FD.
Proof.
  unfold DeclScope, DeclScopeL. rewrite Forall_forall. split.
  - intros H [i fd] Hi%elem_of_imap_pair. simpl in *. destruct (H i fd Hi) as [Hq Hb]. split.
    + apply Forall_forall. intros n Hn. apply Isolated_iff. by apply Hq.
    + apply Forall_forall. intros [[n bd] o] Hs. destruct (Hb n bd o Hs) as (? & ? & ?).
      split_and!; [done|done|by apply Isolated_iff].
  - intros H i fd Hi. destruct (H (i, fd)) as [Hq Hb]; [by apply elem_of_imap_pair|]. cbn [fst snd] in Hq, Hb.
    split.
    + intros n Hn. apply Isolated_iff. by eapply Forall_forall in Hq.
    + intros n bd o Hs. eapply Forall_forall in Hb; [|exact Hs]. destruct Hb as (? & ? & ?).
      split_and!; [done|done|by apply Isolated_iff].
Qed.

#[global] Instance IsolatedL_dec e FD i n : Decision (IsolatedL e FD i n).
Proof. unfold IsolatedL. apply _. Defined.

#[global] Instance DeclScope_dec e FD : Decision (DeclScope e FD).
Proof. destruct (decide (DeclScopeL e FD)) as [H|H]; [left|right]; by rewrite DeclScope_iff. Defined.

#[global] Instance SinglyBoundAgainst_dec e FD Lb Rb : Decision (SinglyBoundAgainst e FD Lb Rb).
Proof. unfold SinglyBoundAgainst. apply _. Defined.

#[global] Instance SinglyBound_dec P b : Decision (SinglyBound P b).
Proof. unfold SinglyBound. apply _. Defined.

(** ** The global condition gives the local scope discipline *)

Lemma regions_of_app l1 l2 : regions_of (l1 ++ l2) = regions_of l1 ++ regions_of l2.
Proof. unfold regions_of. apply omap_app. Qed.

Lemma NoDup_mjoin_fmap {A B} (f : A → list B) (l : list A) i x : NoDup (mjoin (f <$> l)) → l !! i = Some x → NoDup (f x).
Proof.
  revert i. induction l as [|y l IH]; intros [|i] Hnd Hi; simpl in *; try done.
  - injection Hi as <-. by apply NoDup_app in Hnd as [? _].
  - apply NoDup_app in Hnd as (_ & _ & Hnd). by apply (IH i).
Qed.

Lemma NoDup_regions_pats ps k p :
  NoDup (regions_of (mjoin (List.map pat_binders_names ps))) → ps !! k = Some p → NoDup (regions_of (pat_binders_names p)).
Proof.
  revert k. induction ps as [|q ps IH]; intros [|k] Hnd Hk; simpl in *; try done; rewrite regions_of_app in Hnd.
  - injection Hk as <-. by apply NoDup_app in Hnd as [? _].
  - apply NoDup_app in Hnd as (_ & _ & Hnd). by apply (IH k).
Qed.

Lemma others_contains pats i j p q n :
  pats !! i = Some p → pats !! j = Some q → i ≠ j → n ∈ pat_names q → n ∈ others pats i.
Proof.
  intros Hi Hj Hij Hn. unfold others. apply elem_of_list_join. exists (pat_names q). split; [done|].
  apply elem_of_list_In, in_map, elem_of_list_In. destruct (decide (j < i)).
  - apply elem_of_list_lookup. exists j. by rewrite lookup_delete_lt.
  - apply elem_of_list_lookup. exists (j - 1). rewrite lookup_delete_ge by lia.
    by replace (Datatypes.S (j - 1)) with j by lia.
Qed.

Lemma bs_names_contains bs b n : b ∈ bs → n ∈ lty_names b.2 → n ∈ bs_names bs.
Proof.
  intros Hb Hn. unfold bs_names. apply elem_of_list_join. exists (NVar b.1 :: lty_names b.2).
  split; [by right|]. apply elem_of_list_fmap. by exists b.
Qed.

Lemma bs_names_but_contains bs h j c n : bs !! j = Some c → j ≠ h → n ∈ lty_names c.2 → n ∈ bs_names_but bs h.
Proof.
  revert h j. induction bs as [|b bs IH]; intros h j Hj Hjh Hn; [done|].
  destruct h as [|h], j as [|j]; simpl in Hj |- *; try lia.
  - assert (n ∈ bs_names bs) by (eapply bs_names_contains; [by eapply elem_of_list_lookup_2|done]). set_solver.
  - injection Hj as <-. unfold lty_names, loc_names in Hn. set_solver.
  - assert (n ∈ bs_names_but bs h) by (apply (IH h j); [done|lia|done]). set_solver.
Qed.

(** The local hypotheses: distinct region binders, and the main scope
    condition, of one expression or clause. *)
Definition LocalSB (e : Expr) : Prop := NoDup (regions_of (expr_binders e)) ∧ MainScope e.
Definition LocalSBPat (p : Pat) : Prop :=
  NoDup (regions_of (pat_binders_names p)) ∧ ∀ n bd o, (n, bd, o) ∈ pat_sites p → n ∉ o.

Lemma site_lift pre post (l : list Site) n bd o : (n, bd, o) ∈ l → (n, bd, pre ++ o ++ post) ∈ site_out pre post <$> l.
Proof. intros H. apply elem_of_site_out. by eexists (n, bd, o). Qed.

Theorem LocalSB_ScopeDisc e : LocalSB e → ScopeDisc e.
Proof.
  induction e using Expr_ind' with (Q := λ p, LocalSBPat p → ScopeDiscPat p); intros [Hnd Hsc]; simpl in *; try done.
  - rewrite regions_of_app in Hnd. apply NoDup_app in Hnd as (Hnd1 & _ & Hnd2).
    assert (Hs1 : ∀ n bd o, (n, bd, o) ∈ sites e1 → n ∉ (NVar x :: lty_names t) ++ o ++ expr_names e2).
    { intros n bd o H. apply (Hsc n bd). apply elem_of_app. left. by apply site_lift. }
    assert (Hs2 : ∀ n bd o, (n, bd, o) ∈ sites e2 → n ∉ (NVar x :: lty_names t ++ expr_names e1) ++ o ++ []).
    { intros n bd o H. apply (Hsc n bd). apply elem_of_app. right. by apply site_lift. }
    split_and!.
    + apply IHe1. split; [done|]. intros n bd o H Ho. apply (Hs1 _ _ _ H). set_solver.
    + apply IHe2. split; [done|]. intros n bd o H Ho. apply (Hs2 _ _ _ H). set_solver.
    + intros n Hn. apply elem_of_ar in Hn as [Hn Hs]. destruct (binders_sites _ _ Hn Hs) as (bd & o & H).
      pose proof (Hs1 _ _ _ H). set_solver.
    + intros n Hn. apply elem_of_ar in Hn as [Hn Hs]. destruct (binders_sites _ _ Hn Hs) as (bd & o & H).
      pose proof (Hs2 _ _ _ H). set_solver.
  - assert (Hs0 : ∀ n bd o, (n, bd, o) ∈ sites e → n ∉ (loc_names l ++ locexpr_names le) ++ o ++ []).
    { intros n bd o H. apply (Hsc n bd). right. by apply site_lift. }
    assert (Hown : NAtom (loc_atom l) ∉ pos_names (loc_pos l) ++ locexpr_names le).
    { apply (Hsc _ e). by left. }
    split_and!.
    + apply IHe. split; [done|]. intros n bd o H Ho. apply (Hs0 _ _ _ H). set_solver.
    + set_solver.
    + intros n Hn. apply elem_of_ar in Hn as [Hn Hs]. destruct (binders_sites _ _ Hn Hs) as (bd & o & H).
      pose proof (Hs0 _ _ _ H). set_solver.
  - apply NoDup_cons in Hnd as [HR Hnd].
    assert (Hs0 : ∀ n bd o, (n, bd, o) ∈ sites e → n ∉ [NRegion R] ++ o ++ []).
    { intros n bd o H. apply (Hsc n bd). right. by apply site_lift. }
    split.
    + apply IHe. split; [done|]. intros n bd o H Ho. apply (Hs0 _ _ _ H). set_solver.
    + intros n Hn ->. apply elem_of_ar in Hn as [Hn _]. apply HR, elem_of_regions_of, Hn.
  - assert (Hsk : ∀ k p n bd o, pats !! k = Some p → (n, bd, o) ∈ pat_sites p →
              n ∉ (val_names v ++ others pats k) ++ o ++ []).
    { intros k p n bd o Hk Hp. apply (Hsc n bd). apply elem_of_sites_case. eexists k, p, _. split_and!; [done|exact Hp|done]. }
    assert (Hbk : ∀ k p n, pats !! k = Some p → n ∈ ar (pat_binders_names p) →
              ∃ bd o, (n, bd, o) ∈ pat_sites p).
    { intros k p n Hk Hn. apply elem_of_ar in Hn as [Hn Hs]. rewrite Forall_lookup in H.
      destruct p as [K bs e0]. simpl in Hn. apply elem_of_app in Hn as [Hn|Hn].
      - apply elem_of_list_join in Hn as (l & Hn & Hl). apply elem_of_list_fmap in Hl as (b & -> & Hb).
        apply elem_of_list_lookup in Hb as [h Hh]. apply elem_of_cons in Hn as [->|Hn]; [done|].
        apply elem_of_list_singleton in Hn as ->. eexists _, _. apply (elem_of_pat_sites K bs e0). left. by exists h, b.
      - destruct (binders_sites _ _ Hn Hs) as (bd & o & Hs'). eexists _, _. apply (elem_of_pat_sites K bs e0). right.
        eexists. split; [exact Hs'|done]. }
    split_and!.
    + clear Hbk. assert (Hall : ∀ k p, pats !! k = Some p → ScopeDiscPat p).
      { intros k p Hk. rewrite Forall_lookup in H. apply (H k p Hk). split.
        - by eapply NoDup_regions_pats.
        - intros n bd o Hs Ho. apply (Hsk k p n bd o Hk Hs). set_solver. }
      clear -Hall. induction pats as [|p pats IH]; [done|]. split; [by apply (Hall 0)|].
      apply IH. intros k q Hk. by apply (Hall (Datatypes.S k)).
    + intros k p Hk n Hn. destruct (Hbk k p n Hk Hn) as (bd & o & Hs). pose proof (Hsk _ _ _ _ _ Hk Hs). set_solver.
    + intros i j p q Hi Hj Hij n Hn Hq. destruct (Hbk i p n Hi Hn) as (bd & o & Hs).
      apply (Hsk _ _ _ _ _ Hi Hs). pose proof (others_contains _ _ _ _ _ _ Hi Hj Hij Hq). set_solver.
  - assert (Hs0 : ∀ n bd o, (n, bd, o) ∈ sites e → n ∉ bs_names bs ++ o ++ []).
    { intros n bd o H. apply (Hsc n bd). apply (elem_of_pat_sites K bs e). right. eexists. split; [exact H|done]. }
    split_and!.
    + apply IHe. split.
      * rewrite regions_of_app in Hnd. apply NoDup_app in Hnd as (_ & _ & Hnd). done.
      * intros n bd o H Ho. apply (Hs0 _ _ _ H). set_solver.
    + intros n Hn b Hb Hnb. apply elem_of_ar in Hn as [Hn Hs]. destruct (binders_sites _ _ Hn Hs) as (bd & o & H).
      apply (Hs0 _ _ _ H). apply elem_of_app. left. by eapply bs_names_contains.
    + intros i j b c Hi Hj Hij Hn.
      apply (Hsc (NAtom (loc_atom (lty_loc b.2))) e (bs_names_but bs i)).
      * apply (elem_of_pat_sites K bs e). left. by exists i, b.
      * by eapply bs_names_but_contains.
Qed.

Theorem SinglyBound_ScopeDisc_main e FD Lb Rb : SinglyBoundAgainst e FD Lb Rb → ScopeDisc e.
Proof.
  intros (_ & Hr & Hm & _). apply LocalSB_ScopeDisc. split; [|done].
  unfold sb_regions in Hr. by apply NoDup_app in Hr as [? _].
Qed.

Theorem SinglyBound_ScopeDisc_body e FD Lb Rb i fd :
  SinglyBoundAgainst e FD Lb Rb → FD !! i = Some fd → ScopeDisc (fd_body fd).
Proof.
  intros (_ & Hr & _ & Hd) Hi. apply LocalSB_ScopeDisc. split.
  - unfold sb_regions in Hr. apply NoDup_app in Hr as (_ & _ & Hr). apply NoDup_app in Hr as [Hr _].
    pose proof (NoDup_mjoin_fmap _ _ _ _ Hr Hi) as H. simpl in H. by apply NoDup_app in H as (_ & _ & ?).
  - intros n bd o H. by destruct (proj2 (Hd i fd Hi) n bd o H) as [? _].
Qed.

(** ** Admission *)

(** Admission's components, and the T-Program derivation's premises at the
    supplied bootstrap data: its root takes [R_b] and [L_b], and its initial
    contexts carry [τ_b], the type [Θ_{P;b}] gives [R_b]. *)
Theorem admitted_inv P b Θ t τ̂ Ω' :
  AdmittedWith P b Θ t τ̂ Ω' →
  IsProgTheta P b Θ ∧ Θ !! b_reg b = Some (b_ty b) ∧ DeclaredAnn P b ∧ SinglyBound P b ∧
  WfDecl (top_decls P) ∧ FunNamesUnique (top_funs P) ∧
  Forall (λ fd, expr_locvals (fd_body fd) = []) (top_funs P) ∧ expr_locvals (top_main P) = [] ∧
  (∀ fd, fd ∈ top_funs P → Typing (top_decls P) (top_funs P) (JFun (MkFJ Θ fd))) ∧
  (∀ x, x ∈ ac_N Ω' → ¬ ∃ π, PathsReg (top_decls P) Θ (b_reg b) π ∧ x = MkLoc (b_atom b) (MkPos (b_reg b) π)) ∧
  (∀ x, x ∈ ac_U Ω' → pos_path (loc_pos x) = []) ∧
  ∃ ks k A0 N0 Oc,
    t = RNode (MkTLabel (RProgram (b_reg b) (b_atom b)) (JProg (MkPrJ Θ P τ̂ Ω'))) ks ∧
    ks !! length (top_funs P) = Some k ∧ TValid (top_decls P) (top_funs P) k ∧
    tconcl k = JExp (MkEJ Θ (MkTyCtx ∅ ∅ {[loc_root (b_atom b) (b_reg b) := LStart (b_reg b) (b_ty b)]})
                       (MkAlCtx A0 N0 ∅) (top_main P) τ̂ Oc) ∧
    StartedOnly (top_decls P) Θ (b_reg b) (b_atom b) A0 ∧ SeedSet (top_decls P) Θ (b_reg b) (b_atom b) N0 ∧
    AlCtxEq Oc Ω'.
Proof.
  intros (_ & Hda & Hsb & Hθ & Hv & Hroot). destruct t as [lab ks]. simpl in Hroot. subst lab.
  pose proof (program_theta_boot _ _ _ Hθ) as Hb.
  apply adequacy_Program in Hv as (Hr & Hlen & Hf & (k & Hk & Hvk & Hm)).
  destruct Ω' as [A' N' U']. destruct Hr as (_ & _ & Hwf & Hfu & Hlf & Hlm & _ & HN' & HU').
  apply ExpPrem_inv in Hm as (G & A0 & N0 & U0 & Oc & Hck & (τR & HΘ & ->) & HA0 & HN0 & <- & HO).
  rewrite Hb in HΘ. injection HΘ as <-.
  split_and!; try done.
  - by apply program_theta_lookup.
  - intros fd Hfd. apply elem_of_list_lookup in Hfd as [i Hi].
    destruct (lookup_lt_is_Some_2 ks i) as [ki Hki]; [rewrite Hlen; apply lookup_lt_Some in Hi; lia|].
    destruct (Hf i fd ki Hi Hki) as [Hvi Hci]. rewrite <-Hci. by apply tree_Typing.
  - exists ks, k, A0, N0, Oc. done.
Qed.

(** The inductive program judgment follows. Its constructor's bootstrap
    data are not in the judgment, so the converse does not fix [b]:
    admission asks for the tree. *)
Corollary admitted_typing P b Θ t τ̂ Ω' :
  AdmittedWith P b Θ t τ̂ Ω' → Typing (top_decls P) (top_funs P) (JProg (MkPrJ Θ P τ̂ Ω')).
Proof. intros (_ & _ & _ & _ & Hv & Hroot). destruct t as [lab ks]. simpl in Hroot. subst lab. by apply tree_Typing in Hv. Qed.

(** Domain results on admitted syntax: each declaration is [Function(f)]'s
    answer, computed or not; its scheme has the rule's form, with distinct
    quantified atoms and parameters; argument substitution is defined at
    the right arity; and its body has the local scope discipline. *)
Theorem admitted_fun_domain P b Θ t τ̂ Ω' fd :
  AdmittedWith P b Θ t τ̂ Ω' → fd ∈ top_funs P →
  FunctionLookup (top_funs P) (fd_name fd) (fd_scheme fd) (fd_params fd) (fd_body fd) ∧
  function_lookup (top_funs P) (fd_name fd) = Some (fd_scheme fd, fd_params fd, fd_body fd) ∧
  SchemeForm (fd_scheme fd) ∧ length (fd_params fd) = length (sch_args (fd_scheme fd)) ∧
  NoDup (fd_params fd) ∧ NoDup (sch_quant (fd_scheme fd)).*1 ∧
  (∀ vs, length vs = length (fd_params fd) → is_Some (vec_subst (fd_params fd) vs)) ∧
  ScopeDisc (fd_body fd).
Proof.
  intros Ha Hfd. pose proof Ha as (_ & _ & Hsb & _).
  destruct (admitted_inv _ _ _ _ _ _ Ha) as (_ & _ & _ & _ & _ & Hfu & _ & _ & Hty & _).
  pose proof (FunctionLookup_exists _ _ Hfu Hfd) as Hfl.
  specialize (Hty fd Hfd). inversion Hty; subst.
  match goal with Hr : Rule_FunDef _ _ _ |- _ => destruct Hr as (Hsf & Hl & Hq & Hp & _) end.
  apply elem_of_list_lookup in Hfd as [i Hi].
  split_and!; try done.
  - by apply function_lookup_spec.
  - intros vs Hvs. by apply vec_subst_Some.
  - by eapply SinglyBound_ScopeDisc_body.
Qed.

Corollary admitted_ScopeDisc_main P b : IsAdmitted P b → ScopeDisc (top_main P).
Proof. intros (Θ & t & τ̂ & Ω' & _ & _ & Hsb & _). by eapply SinglyBound_ScopeDisc_main. Qed.

(** ** Initialization foundations

    The facts about [M_0 = {L_b^{R_b} ↦ zeroCursor(τ_b)}] and [S_0 = ε]
    that follow from admission directly. They are foundations of
    lem:initial-cfgwf, not that lemma: its configuration invariant and its
    discharged-derivation obligations are not proved here. *)

Section init.
  Context (P : Top) (b : Boot) (Θ : Theta) (t : rtree TLabel) (τ̂ : LTy) (Ω' : AlCtx).
  Context (Ha : AdmittedWith P b Θ t τ̂ Ω').

  Local Notation DD := (top_decls P).
  Local Notation M0 := (init_menv (top_decls P) b).

  Lemma init_wfdecl : WfDecl DD.
  Proof. by destruct (admitted_inv _ _ _ _ _ _ Ha) as (_ & _ & _ & _ & ? & _). Qed.

  Lemma init_theta_boot : Θ !! b_reg b = Some (b_ty b).
  Proof. by destruct (admitted_inv _ _ _ _ _ _ Ha) as (_ & ? & _). Qed.

  (** The bootstrap binding, its zero cursor (defined, by [⊢data]), and its
      cursor type. *)
  Theorem init_binding :
    M0 !! loc_root (b_atom b) (b_reg b) = Some (zero_cursor DD (b_ty b)) ∧
    (∀ l c, M0 !! l = Some c → l = loc_root (b_atom b) (b_reg b) ∧ c = zero_cursor DD (b_ty b)) ∧
    IsZeroCursor DD (b_ty b) (zero_cursor DD (b_ty b)) ∧ IsCursor DD (b_ty b) (zero_cursor DD (b_ty b)).
  Proof.
    pose proof (zero_cursor_spec (DD := DD) (b_ty b) init_wfdecl) as Hz.
    split_and!; [unfold init_menv; by rewrite lookup_singleton| |done|by apply IsZeroCursor_IsCursor].
    intros l c Hl. unfold init_menv in Hl. apply lookup_singleton_Some in Hl as [<- <-]. done.
  Qed.

  Theorem init_atoms_unique : MAtomsUnique M0.
  Proof. intros l1 l2 c1 c2 H1 H2 _. unfold init_menv in H1, H2. apply lookup_singleton_Some in H1 as [<- _]. by apply lookup_singleton_Some in H2 as [<- _]. Qed.

  Theorem init_keys_typed : MKeysTyped DD Θ M0.
  Proof.
    intros l c Hl. unfold init_menv in Hl. apply lookup_singleton_Some in Hl as [<- <-]. exists (b_ty b), (b_ty b). simpl.
    split_and!; [apply init_theta_boot|constructor|]. by destruct init_binding as (_ & _ & _ & ?).
  Qed.

  Theorem init_mwf : MWF DD Θ M0.
  Proof. split; [apply init_keys_typed|apply init_atoms_unique]. Qed.

  (** [AllocatedPositions(M_0) = {R_b.π | π ∈ paths(τ_b)}]. *)
  Theorem init_allocpos ρ : AllocPos DD Θ M0 ρ ↔ pos_region ρ = b_reg b ∧ PathOf DD (b_ty b) (pos_path ρ).
  Proof.
    rewrite (AllocPos_iff_binding (DD := DD) (Θ := Θ)) by apply init_keys_typed. split.
    - intros (Lx & π0 & π1 & c0 & τR & τ0 & Hd & Hp & HΘ & Ht & Hpo).
      unfold init_menv in Hd. apply lookup_singleton_Some in Hd as [Hd _]. injection Hd as _ HR <-. simpl in Hp.
      rewrite <-HR, init_theta_boot in HΘ. injection HΘ as <-. apply TypeAt_nil_inv in Ht as ->. by rewrite Hp.
    - destruct ρ as [R π]. simpl. intros [-> Hπ]. exists (b_atom b), [], π, (zero_cursor DD (b_ty b)), (b_ty b), (b_ty b).
      split_and!; [unfold init_menv; by rewrite lookup_singleton|done|apply init_theta_boot|constructor|done].
  Qed.

  (** The empty store: write-once, a write log at every set of positions,
      in particular at [AllocatedPositions(M_0)]. *)
  Theorem init_store : WriteOnce [] ∧ (∀ W, WLog W []) ∧ RuntimeStoreWF DD Θ M0 [] ∧ addrs [] = [].
  Proof.
    assert (Hwo : WriteOnce []) by constructor.
    split_and!; [done| |split; [by intros ? ?%not_elem_of_nil|done]|done].
    intros W. split; [by intros ? ?%not_elem_of_nil|done].
  Qed.
  (** [M_0] resolves exactly the bootstrap atom at the paths of [τ_b], to
      the projections of the zero cursor, each with root index [0]. *)
  Theorem init_resolve L π c :
    MRes DD Θ M0 (MkLoc L (MkPos (b_reg b) π)) c ↔
    L = b_atom b ∧ PathOf DD (b_ty b) π ∧ proj (zero_cursor DD (b_ty b)) π = Some c.
  Proof.
    split.
    - intros (π0 & π1 & τR & τ0 & c0 & Hd & Hp & HΘ & Ht & Hpo & Hpr). simpl in *.
      unfold init_menv in Hd. apply lookup_singleton_Some in Hd as [Hd <-]. injection Hd as -> <-.
      rewrite init_theta_boot in HΘ. injection HΘ as <-. apply TypeAt_nil_inv in Ht as ->. simpl in Hp. by subst.
    - intros (-> & Hpo & Hpr). exists [], π, (b_ty b), (b_ty b), (zero_cursor DD (b_ty b)). simpl.
      split_and!; [unfold init_menv; by rewrite lookup_singleton|done|apply init_theta_boot|constructor|done|done].
  Qed.

  Theorem init_root_zero l c : MRes DD Θ M0 l c → cur_idx c = 0.
  Proof.
    destruct l as [L [R π]]. intros Hr. pose proof Hr as (π0 & π1 & τR & τ0 & c0 & Hd & _). simpl in Hd.
    unfold init_menv in Hd. apply lookup_singleton_Some in Hd as [Hd _]. injection Hd as _ <- _.
    apply init_resolve in Hr as (_ & Hpo & Hpr).
    destruct init_binding as (_ & _ & Hz & _). pose proof (IsZeroCursor_root_at _ _ _ Hz Hpo) as H0.
    unfold root_at in H0. rewrite Hpr in H0. by injection H0.
  Qed.
End init.

(** The initial state from an admission witness. *)
Corollary init_of_admitted P b :
  IsAdmitted P b →
  ∃ Θ, program_theta P b = Some Θ ∧ init_cfg P b Θ = MkCfg Θ [] (init_menv (top_decls P) b) (top_main P) ∧
    MWF (top_decls P) Θ (init_menv (top_decls P) b) ∧ RuntimeStoreWF (top_decls P) Θ (init_menv (top_decls P) b) [].
Proof.
  intros (Θ & t & τ̂ & Ω' & Ha). exists Θ. pose proof Ha as (_ & _ & _ & Hθ & _).
  split_and!; [done|done|by eapply init_mwf|]. by destruct (init_store P b Θ) as (_ & _ & ? & _).
Qed.
