(** * Freshen and lexical renaming: facts

    - [freshen_defined]: [freshen sup e] is defined exactly when [sup]
      has one name per binding occurrence of [e], of its sort, in the
      order [expr_binders e] lists them.
    - [freshen_binders]: the result's binding occurrences are [sup], in
      order; so they are distinct and avoid what [sup] avoids.
    - [freshen_alpha]: when [sup] is duplicate-free and avoids every name
      of [e], the result is α-equivalent to [e]. Each renamed occurrence
      stays attached to its binder.
    - [freshen_free]: the result has exactly the free occurrences of [e]
      ([alpha_FreeIn], [alpha_sym]). Calls are kept ([dapp_calls] in
      [SoCal.Results.Prepare]).
    - Determinism: [freshen] is a function of [sup] and [e]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Syntax Names Results.Names Rename.

(** Induction over expressions and clauses together, both conclusions. *)
Lemma Expr_mutind (P : Expr → Prop) (Q : Pat → Prop) :
  (∀ v, P (EVal v)) → (∀ f locs args, P (EApp f locs args)) → (∀ K l args, P (EData K l args)) →
  (∀ x t e1 e2, P e1 → P e2 → P (ELet x t e1 e2)) → (∀ l le e, P e → P (ELetLoc l le e)) →
  (∀ R τ e, P e → P (ELetRegion R τ e)) → (∀ v pats, Forall Q pats → P (ECase v pats)) →
  (∀ K bs e, P e → Q (PClause K bs e)) → (∀ e, P e) ∧ (∀ p, Q p).
Proof. intros. split; [apply (Expr_ind' P Q)|apply (Pat_ind' P Q)]; assumption. Qed.

(** ** Sorts *)

Definition SameSorts (l1 l2 : list Name) : Prop := Forall2 (λ a b, sort_of a = sort_of b) l1 l2.

Lemma as_var_sort n x : sort_of n = 2 → NVar (as_var n x) = n.
Proof. by destruct n. Qed.
Lemma as_atom_sort n L : sort_of n = 0 → NAtom (as_atom n L) = n.
Proof. by destruct n. Qed.
Lemma as_region_sort n R : sort_of n = 1 → NRegion (as_region n R) = n.
Proof. by destruct n. Qed.

Lemma take_Some n sup s sup' : take n sup = Some (s, sup') ↔ sup = s :: sup' ∧ sort_of s = sort_of n.
Proof.
  destruct sup as [|s0 sup0]; simpl; [split; [done|by intros [? _]]|].
  destruct (decide _) as [H|H]; split.
  - by intros [= <- <-].
  - by intros [[= -> ->] _].
  - done.
  - intros [[= -> ->] ?]. done.
Qed.

(** Sort-consistent contexts: each pair renames within one sort. *)
Definition SortOK (Γ : Ren) : Prop := Forall (λ ab, sort_of ab.1 = sort_of ab.2) Γ.

Lemma ren_lookup_sort Γ n : SortOK Γ → sort_of (ren_lookup Γ n) = sort_of n.
Proof.
  induction 1 as [|[a b] Γ Hab _ IH]; [done|]. simpl in *. destruct (decide (a = n)) as [->|]; [done|]. done.
Qed.

Lemma ren_atom_name Γ L : SortOK Γ → NAtom (ren_atom Γ L) = ren_lookup Γ (NAtom L).
Proof. intros H. unfold ren_atom. apply as_atom_sort. by rewrite ren_lookup_sort. Qed.
Lemma ren_region_name Γ R : SortOK Γ → NRegion (ren_region Γ R) = ren_lookup Γ (NRegion R).
Proof. intros H. unfold ren_region. apply as_region_sort. by rewrite ren_lookup_sort. Qed.
Lemma ren_var_name Γ x : SortOK Γ → NVar (ren_var Γ x) = ren_lookup Γ (NVar x).
Proof. intros H. unfold ren_var. apply as_var_sort. by rewrite ren_lookup_sort. Qed.

(** ** The binders of a result *)

Lemma pat_binders_names_eq K bs e :
  pat_binders_names (PClause K bs e) =
  mjoin ((λ b : Var * LTy, [NVar b.1; NAtom (loc_atom (lty_loc b.2))]) <$> bs) ++ expr_binders e.
Proof. done. Qed.

Definition bnames (bs : list (Var * LTy)) : list Name :=
  mjoin ((λ b : Var * LTy, [NVar b.1; NAtom (loc_atom (lty_loc b.2))]) <$> bs).

Lemma bnames_cons b bs : bnames (b :: bs) = [NVar b.1; NAtom (loc_atom (lty_loc b.2))] ++ bnames bs.
Proof. done. Qed.

Lemma fr_binders_spec Γ bs sup bs' P sup' :
  fr_binders Γ bs sup = Some (bs', P, sup') →
  ∃ used, sup = used ++ sup' ∧ SameSorts used (bnames bs) ∧ bnames bs' = used ∧
    length bs' = length bs ∧ P = binder_pairs bs bs' ∧
    Forall2 (λ b b', lty_ty b.2 = lty_ty b'.2 ∧ loc_pos (lty_loc b'.2) = ren_pos Γ (loc_pos (lty_loc b.2))) bs bs'.
Proof.
  revert sup bs' P sup'. induction bs as [|[x t] bs IH]; intros sup bs' P sup' H; simpl in H.
  - injection H as <- <- <-. exists []. split_and!; done || constructor.
  - destruct (take (NVar x) sup) as [[nx sup1]|] eqn:E1; [|done]. simpl in H.
    destruct (take _ sup1) as [[na sup2]|] eqn:E2; [|done]. simpl in H.
    destruct (fr_binders Γ bs sup2) as [[[bs'' P'] sup3]|] eqn:E3; [|done]. simpl in H.
    injection H as <- <- <-. apply take_Some in E1 as [-> Hs1]. apply take_Some in E2 as [-> Hs2].
    destruct (IH _ _ _ _ E3) as (used & -> & Hss & Hb & Hl & HP & HF).
    exists (nx :: na :: used). split_and!.
    + done.
    + rewrite bnames_cons. simpl. constructor; [done|]. constructor; [done|]. done.
    + rewrite bnames_cons, Hb. simpl. rewrite as_var_sort, as_atom_sort by done. done.
    + simpl. by rewrite Hl.
    + simpl. rewrite HP. simpl. rewrite as_var_sort, as_atom_sort by done. done.
    + constructor; [|done]. simpl. done.
Qed.

Lemma SameSorts_app l1 l2 l1' l2' : SameSorts l1 l1' → SameSorts l2 l2' → SameSorts (l1 ++ l2) (l1' ++ l2').
Proof. apply Forall2_app. Qed.

(** One induction over expressions and clauses, carrying the clause lists. *)
Theorem fr_spec :
  (∀ e Γ sup e' sup', fr Γ e sup = Some (e', sup') →
     ∃ used, sup = used ++ sup' ∧ SameSorts used (expr_binders e) ∧ expr_binders e' = used) ∧
  (∀ p Γ sup p' sup', fr_pat Γ p sup = Some (p', sup') →
     ∃ used, sup = used ++ sup' ∧ SameSorts used (pat_binders_names p) ∧ pat_binders_names p' = used).
Proof.
  apply (Expr_mutind
    (λ e, ∀ Γ sup e' sup', fr Γ e sup = Some (e', sup') →
       ∃ used, sup = used ++ sup' ∧ SameSorts used (expr_binders e) ∧ expr_binders e' = used)
    (λ p, ∀ Γ sup p' sup', fr_pat Γ p sup = Some (p', sup') →
       ∃ used, sup = used ++ sup' ∧ SameSorts used (pat_binders_names p) ∧ pat_binders_names p' = used)).
  - intros v Γ sup e' sup' [= <- <-]. exists []. split_and!; done || constructor.
  - intros f locs args Γ sup e' sup' [= <- <-]. exists []. split_and!; done || constructor.
  - intros K l args Γ sup e' sup' [= <- <-]. exists []. split_and!; done || constructor.
  - intros x t e1 e2 IH1 IH2 Γ sup e' sup' H. simpl in H.
    destruct (take (NVar x) sup) as [[nx sup1]|] eqn:E1; [|done]. simpl in H.
    destruct (fr Γ e1 sup1) as [[e1' sup2]|] eqn:E2; [|done]. simpl in H.
    destruct (fr _ e2 sup2) as [[e2' sup3]|] eqn:E3; [|done]. simpl in H. injection H as <- <-.
    apply take_Some in E1 as [-> Hs].
    destruct (IH1 _ _ _ _ E2) as (u1 & -> & Hs1 & Hb1). destruct (IH2 _ _ _ _ E3) as (u2 & -> & Hs2 & Hb2).
    exists (nx :: u1 ++ u2). split_and!; [simpl; by rewrite app_assoc|constructor; [done|by apply SameSorts_app]|].
    simpl. rewrite Hb1, Hb2, as_var_sort by done. done.
  - intros l le e0 IH Γ sup e' sup' H. simpl in H.
    destruct (take _ sup) as [[na sup1]|] eqn:E1; [|done]. simpl in H.
    destruct (fr _ e0 sup1) as [[e0' sup2]|] eqn:E2; [|done]. simpl in H. injection H as <- <-.
    apply take_Some in E1 as [-> Hs]. destruct (IH _ _ _ _ E2) as (u & -> & Hs' & Hb).
    exists (na :: u). split_and!; [done|by constructor|]. simpl. rewrite Hb, as_atom_sort by done. done.
  - intros R τ e0 IH Γ sup e' sup' H. simpl in H.
    destruct (take _ sup) as [[nr sup1]|] eqn:E1; [|done]. simpl in H.
    destruct (fr _ e0 sup1) as [[e0' sup2]|] eqn:E2; [|done]. simpl in H. injection H as <- <-.
    apply take_Some in E1 as [-> Hs]. destruct (IH _ _ _ _ E2) as (u & -> & Hs' & Hb).
    exists (nr :: u). split_and!; [done|by constructor|]. simpl. rewrite Hb, as_region_sort by done. done.
  - intros v pats IH Γ sup e' sup' H. simpl in H.
    destruct ((fix go (ps : list Pat) (s : list Name) : option (list Pat * list Name) :=
           match ps with
           | [] => Some ([], s)
           | p :: ps' => '(p', s1) ← fr_pat Γ p s; '(ps'', s2) ← go ps' s1; Some (p' :: ps'', s2)
           end) pats sup) as [[pats' sup1]|] eqn:E; [|done]. simpl in H. injection H as <- <-.
    simpl. revert sup pats' E. induction IH as [|p ps IHp _ IHps]; intros sup pats' E.
    + injection E as <- <-. exists []. split_and!; done || constructor.
    + destruct (fr_pat Γ p sup) as [[p' s1]|] eqn:Ep; [|done]. simpl in E.
      destruct (_ ps s1) as [[ps'' s2]|] eqn:Eps; [|done]. simpl in E. injection E as <- <-.
      destruct (IHp _ _ _ _ Ep) as (u1 & -> & Hs1 & Hb1). destruct (IHps _ _ Eps) as (u2 & -> & Hs2 & Hb2).
      exists (u1 ++ u2). split_and!; [by rewrite app_assoc|by apply SameSorts_app|]. simpl. by rewrite Hb1, Hb2.
  - intros K bs e0 IH Γ sup p' sup' H. simpl in H.
    destruct (fr_binders Γ bs sup) as [[[bs' P] sup1]|] eqn:E1; [|done]. simpl in H.
    destruct (fr _ e0 sup1) as [[e0' sup2]|] eqn:E2; [|done]. simpl in H. injection H as <- <-.
    destruct (fr_binders_spec _ _ _ _ _ _ E1) as (u1 & -> & Hs1 & Hb1 & _).
    destruct (IH _ _ _ _ E2) as (u2 & -> & Hs2 & Hb2).
    exists (u1 ++ u2). split_and!; [by rewrite app_assoc|by apply SameSorts_app|].
    rewrite !pat_binders_names_eq. fold (bnames bs'). by rewrite Hb1, Hb2.
Qed.

Lemma SameSorts_app_inv u l1 l2 :
  SameSorts u (l1 ++ l2) → ∃ u1 u2, u = u1 ++ u2 ∧ SameSorts u1 l1 ∧ SameSorts u2 l2.
Proof. intros H. apply Forall2_app_inv_r in H as (u1 & u2 & H1 & H2 & ->). by exists u1, u2. Qed.

Lemma fr_binders_defined Γ bs used rest :
  SameSorts used (bnames bs) → ∃ bs' P, fr_binders Γ bs (used ++ rest) = Some (bs', P, rest).
Proof.
  revert used. induction bs as [|[x t] bs IH]; intros used Hs.
  - inversion Hs. by exists [], [].
  - rewrite bnames_cons in Hs. simpl in Hs. inversion Hs as [|nx ? u1 ? Hx Hs1]; subst.
    inversion Hs1 as [|na ? u2 ? Ha Hs2]; subst. destruct (IH u2 Hs2) as (bs' & P & H).
    simpl. rewrite decide_True by done. simpl. rewrite decide_True by done. simpl. rewrite H. simpl. by eexists _, _.
Qed.

Theorem fr_defined :
  (∀ e Γ used rest, SameSorts used (expr_binders e) → ∃ e', fr Γ e (used ++ rest) = Some (e', rest)) ∧
  (∀ p Γ used rest, SameSorts used (pat_binders_names p) → ∃ p', fr_pat Γ p (used ++ rest) = Some (p', rest)).
Proof.
  apply (Expr_mutind
    (λ e, ∀ Γ used rest, SameSorts used (expr_binders e) → ∃ e', fr Γ e (used ++ rest) = Some (e', rest))
    (λ p, ∀ Γ used rest, SameSorts used (pat_binders_names p) → ∃ p', fr_pat Γ p (used ++ rest) = Some (p', rest))).
  - intros v Γ used rest Hs. inversion Hs. by eexists.
  - intros f locs args Γ used rest Hs. inversion Hs. by eexists.
  - intros K l args Γ used rest Hs. inversion Hs. by eexists.
  - intros x t e1 e2 IH1 IH2 Γ used rest Hs. simpl in Hs. inversion Hs as [|nx ? u ? Hx Hs']; subst.
    apply SameSorts_app_inv in Hs' as (u1 & u2 & -> & H1 & H2).
    destruct (IH1 Γ u1 (u2 ++ rest) H1) as [e1' E1]. destruct (IH2 ((NVar x, nx) :: Γ) u2 rest H2) as [e2' E2].
    simpl. rewrite decide_True by done. simpl. rewrite <-app_assoc, E1. simpl. rewrite E2. simpl. by eexists.
  - intros l le e0 IH Γ used rest Hs. simpl in Hs. inversion Hs as [|na ? u ? Ha Hs']; subst.
    destruct (IH ((NAtom (loc_atom l), na) :: Γ) u rest Hs') as [e0' E].
    simpl. rewrite decide_True by done. simpl. rewrite E. simpl. by eexists.
  - intros R τ e0 IH Γ used rest Hs. simpl in Hs. inversion Hs as [|nr ? u ? Hr Hs']; subst.
    destruct (IH ((NRegion R, nr) :: Γ) u rest Hs') as [e0' E].
    simpl. rewrite decide_True by done. simpl. rewrite E. simpl. by eexists.
  - intros v pats IH Γ used rest Hs. simpl in Hs.
    assert (Hgo : ∃ ps', (fix go (ps : list Pat) (s : list Name) : option (list Pat * list Name) :=
           match ps with
           | [] => Some ([], s)
           | p :: ps' => '(p', s1) ← fr_pat Γ p s; '(ps'', s2) ← go ps' s1; Some (p' :: ps'', s2)
           end) pats (used ++ rest) = Some (ps', rest)).
    { revert used Hs. induction IH as [|p ps IHp _ IHps]; intros used Hs.
      - inversion Hs. by eexists.
      - simpl in Hs. apply SameSorts_app_inv in Hs as (u1 & u2 & -> & H1 & H2).
        destruct (IHp Γ u1 (u2 ++ rest) H1) as [p' Ep]. destruct (IHps u2 H2) as [ps' Eps].
        rewrite <-app_assoc, Ep. simpl. rewrite Eps. simpl. by eexists. }
    destruct Hgo as [ps' Hgo]. simpl. rewrite Hgo. simpl. by eexists.
  - intros K bs e0 IH Γ used rest Hs. rewrite pat_binders_names_eq in Hs. fold (bnames bs) in Hs.
    apply SameSorts_app_inv in Hs as (u1 & u2 & -> & H1 & H2).
    destruct (fr_binders_defined Γ bs u1 (u2 ++ rest) H1) as (bs' & P & E1).
    destruct (IH (P ++ Γ) u2 rest H2) as [e0' E2].
    simpl. rewrite <-app_assoc, E1. simpl. rewrite E2. simpl. by eexists.
Qed.

(** An admissible supply produces a result, and only an admissible one. *)
Theorem freshen_defined sup e : is_Some (freshen sup e) ↔ SameSorts sup (expr_binders e).
Proof.
  unfold freshen. split.
  - destruct (fr [] e sup) as [[e' [|]]|] eqn:E; intros [e'' H]; try done.
    destruct (proj1 fr_spec e [] sup e' [] E) as (used & -> & Hs & _). by rewrite app_nil_r.
  - intros Hs. destruct (proj1 fr_defined e [] sup [] Hs) as [e' E]. rewrite app_nil_r in E. rewrite E. by eexists.
Qed.

(** The supply is consumed exactly, in order: the result's binding
    occurrences are the supply. *)
Theorem freshen_binders sup e e' : freshen sup e = Some e' → expr_binders e' = sup.
Proof.
  unfold freshen. destruct (fr [] e sup) as [[e0 [|]]|] eqn:E; intros H; try done. injection H as <-.
  destruct (proj1 fr_spec e [] sup e0 [] E) as (used & -> & _ & Hb). by rewrite app_nil_r.
Qed.

Corollary freshen_binders_NoDup sup e e' : freshen sup e = Some e' → NoDup sup → NoDup (expr_binders e').
Proof. intros H. by rewrite (freshen_binders _ _ _ H). Qed.

Corollary freshen_binders_avoid sup e e' (forbidden : list Name) :
  freshen sup e = Some e' → (∀ n, n ∈ sup → n ∉ forbidden) → ∀ n, n ∈ expr_binders e' → n ∉ forbidden.
Proof. intros H. by rewrite (freshen_binders _ _ _ H). Qed.

(** ** Freshen is α-equivalence *)

Lemma elem_of_mjoin_fmap {A B} (f : A → list B) (l : list A) y : y ∈ mjoin (f <$> l) ↔ ∃ x, x ∈ l ∧ y ∈ f x.
Proof.
  rewrite elem_of_list_join. split.
  - intros (ys & Hy & (x & -> & Hx)%elem_of_list_fmap). by exists x.
  - intros (x & Hx & Hy). exists (f x). split; [done|]. apply elem_of_list_fmap. by exists x.
Qed.

Lemma alpha_ren Γ n : NoDup Γ.*2 → n ∉ Γ.*2 → alpha_name Γ n (ren_lookup Γ n).
Proof.
  induction Γ as [|[a b] Γ IH]; simpl; [done|]. intros Hnd Hn. apply NoDup_cons in Hnd as [Hb Hnd].
  destruct (decide (a = n)) as [->|Hne]; [done|]. split; [|apply IH; set_solver].
  clear IH. intros Heq. revert Hb Hn Heq. clear. induction Γ as [|[a' b'] Γ IH]; simpl; [set_solver|].
  destruct (decide (a' = n)); set_solver.
Qed.

Lemma NoDup_drop_mid {A} (l m k : list A) : NoDup (l ++ m ++ k) → NoDup (l ++ k).
Proof.
  rewrite !NoDup_app. intros (Hl & Hlmk & Hm & Hmk & Hk). split_and!; [done| |done].
  intros x Hx Hxk. apply (Hlmk x Hx). apply elem_of_app. by right.
Qed.

Lemma NoDup_move {A} (l : list A) a k : NoDup (l ++ a :: k) → NoDup (a :: l ++ k).
Proof. by rewrite <-Permutation_middle. Qed.

Lemma binder_pairs_rights bs bs' : length bs = length bs' → (binder_pairs bs bs').*2 ≡ₚ bnames bs'.
Proof.
  revert bs'. induction bs as [|[x t] bs IH]; intros [|[x' t'] bs'] Hl; simpl in *; try done; try lia.
  rewrite fmap_app, IH by lia. simpl. rewrite bnames_cons. simpl.
  rewrite (Permutation_app_comm _ [NAtom _; NVar _]). simpl. by rewrite perm_swap.
Qed.

Lemma binder_pairs_SortOK bs bs' : SortOK (binder_pairs bs bs').
Proof.
  revert bs'. induction bs as [|[x t] bs IH]; intros [|[x' t'] bs']; simpl; try constructor.
  apply Forall_app. split; [apply IH|]. repeat constructor.
Qed.

(** The invariant: renamed names are pairwise distinct, are not names of
    the term, and within one sort. *)
Definition FrInv (Γ : Ren) (names : list Name) (sup : list Name) : Prop :=
  SortOK Γ ∧ NoDup (Γ.*2 ++ sup) ∧ ∀ n, n ∈ names → n ∉ Γ.*2 ++ sup.

Lemma FrInv_occ Γ names sup n : FrInv Γ names sup → n ∈ names → alpha_name Γ n (ren_lookup Γ n).
Proof.
  intros (_ & Hnd & Hav) Hn. apply alpha_ren; [by apply NoDup_app in Hnd as [? _]|].
  intros Hn'. apply (Hav n Hn). apply elem_of_app. by left.
Qed.

Lemma FrInv_sub Γ names names' sup : FrInv Γ names sup → (∀ n, n ∈ names' → n ∈ names) → FrInv Γ names' sup.
Proof. intros (H1 & H2 & H3) Hs. split_and!; [done|done|]. intros n Hn. apply H3, Hs, Hn. Qed.

Lemma FrInv_loc Γ names sup l :
  FrInv Γ names sup → (∀ n, n ∈ loc_names l → n ∈ names) → alpha_loc Γ l (ren_loc Γ l).
Proof.
  intros Hi Hs. pose proof Hi as [HS _]. unfold alpha_loc, alpha_pos, ren_loc, ren_pos. simpl.
  rewrite ren_atom_name, ren_region_name by done. split_and!; [| |done]; eapply FrInv_occ; try done;
    apply Hs; unfold loc_names, pos_names; set_solver.
Qed.

Lemma FrInv_pos Γ names sup ρ :
  FrInv Γ names sup → NRegion (pos_region ρ) ∈ names → alpha_pos Γ ρ (ren_pos Γ ρ).
Proof.
  intros Hi Hs. pose proof Hi as [HS _]. unfold alpha_pos, ren_pos. simpl. rewrite ren_region_name by done.
  split; [|done]. by eapply FrInv_occ.
Qed.

Lemma FrInv_val Γ names sup v :
  FrInv Γ names sup → (∀ n, n ∈ val_names v → n ∈ names) → alpha_val Γ v (ren_val Γ v).
Proof.
  intros Hi Hs. pose proof Hi as [HS _]. destruct v as [x|l]; simpl.
  - rewrite ren_var_name by done. eapply FrInv_occ; [done|]. apply Hs. simpl. set_solver.
  - by eapply FrInv_loc.
Qed.

Lemma FrInv_lty Γ names sup t :
  FrInv Γ names sup → (∀ n, n ∈ lty_names t → n ∈ names) → alpha_lty Γ t (ren_lty Γ t).
Proof. intros Hi Hs. split; [done|]. by eapply FrInv_loc. Qed.

Lemma FrInv_le Γ names sup le :
  FrInv Γ names sup → (∀ n, n ∈ locexpr_names le → n ∈ names) → alpha_le Γ le (ren_le Γ le).
Proof.
  intros Hi Hs. pose proof Hi as [HS _]. destruct le as [R τ|l K|t|l K j t]; simpl in *.
  - rewrite ren_region_name by done. split; [|done]. eapply FrInv_occ; [done|]. apply Hs. set_solver.
  - split; [|done]. eapply FrInv_loc; [done|]. intros n Hn. apply Hs. done.
  - eapply FrInv_lty; [done|]. done.
  - split_and!; [eapply FrInv_loc; [done|]; intros n Hn; apply Hs; set_solver|done|done|
      eapply FrInv_lty; [done|]; intros n Hn; apply Hs; set_solver].
Qed.

Lemma FrInv_take Γ names x nx sup1 :
  FrInv Γ names (nx :: sup1) → sort_of nx = sort_of x → FrInv Γ names sup1 ∧ FrInv ((x, nx) :: Γ) names sup1.
Proof.
  intros (HS & Hnd & Hav) Hs. split; split_and!.
  - done.
  - eapply (NoDup_drop_mid _ [nx]). exact Hnd.
  - intros n Hn Hn'. apply (Hav n Hn). set_solver.
  - constructor; [done|done].
  - simpl. by apply NoDup_move.
  - intros n Hn Hn'. apply (Hav n Hn). simpl in Hn'. set_solver.
Qed.

Lemma FrInv_after Γ Γ' names (used sup2 : list Name) :
  FrInv Γ names (used ++ sup2) → SortOK Γ' → (Γ'.*2 ⊆ Γ.*2) → NoDup (Γ'.*2 ++ sup2) → FrInv Γ' names sup2.
Proof.
  intros (HS & Hnd & Hav) HS' Hsub Hnd'. split_and!; [done|done|]. intros n Hn Hn'.
  apply (Hav n Hn). rewrite elem_of_app in Hn' |- *. destruct Hn' as [H|H]; [left; by apply Hsub|].
  right. apply elem_of_app. by right.
Qed.

Lemma Forall2_alpha_binders Γ names sup bs bs' :
  FrInv Γ names sup → (∀ b, b ∈ bs → NRegion (pos_region (loc_pos (lty_loc b.2))) ∈ names) →
  Forall2 (λ b b', lty_ty b.2 = lty_ty b'.2 ∧ loc_pos (lty_loc b'.2) = ren_pos Γ (loc_pos (lty_loc b.2))) bs bs' →
  Forall2 (alpha_binder Γ) bs bs'.
Proof.
  intros Hi Hreg HF. induction HF as [|b b' bs bs' Hbb _ IHF]; constructor.
  - destruct Hbb as [Hty Hpos]. split; [done|]. rewrite Hpos. eapply FrInv_pos; [exact Hi|]. apply Hreg. set_solver.
  - apply IHF. intros b0 Hb0. apply Hreg. set_solver.
Qed.

Theorem fr_alpha :
  (∀ e Γ sup e' sup', fr Γ e sup = Some (e', sup') → FrInv Γ (expr_names e) sup → alpha Γ e e') ∧
  (∀ p Γ sup p' sup', fr_pat Γ p sup = Some (p', sup') → FrInv Γ (pat_names p) sup → alpha_pat Γ p p').
Proof.
  apply (Expr_mutind
    (λ e, ∀ Γ sup e' sup', fr Γ e sup = Some (e', sup') → FrInv Γ (expr_names e) sup → alpha Γ e e')
    (λ p, ∀ Γ sup p' sup', fr_pat Γ p sup = Some (p', sup') → FrInv Γ (pat_names p) sup → alpha_pat Γ p p')).
  - intros v Γ sup e' sup' [= <- <-] Hi. simpl. by eapply FrInv_val.
  - intros f locs args Γ sup e' sup' [= <- <-] Hi. simpl. split_and!; [done| |].
    + apply Forall2_fmap_r, Forall_Forall2_diag, Forall_forall. intros l Hl. eapply FrInv_loc; [done|].
      intros n Hn. cbn [expr_names]. right. apply elem_of_app. left. apply elem_of_mjoin_fmap. by exists l.
    + apply Forall2_fmap_r, Forall_Forall2_diag, Forall_forall. intros v Hv. eapply FrInv_val; [done|].
      intros n Hn. cbn [expr_names]. right. apply elem_of_app. right. apply elem_of_mjoin_fmap. by exists v.
  - intros K l args Γ sup e' sup' [= <- <-] Hi. simpl. split_and!; [done| |].
    + eapply FrInv_loc; [done|]. intros n Hn. cbn [expr_names]. apply elem_of_app. by left.
    + apply Forall2_fmap_r, Forall_Forall2_diag, Forall_forall. intros v Hv. eapply FrInv_val; [done|].
      intros n Hn. cbn [expr_names]. apply elem_of_app. right. apply elem_of_mjoin_fmap. by exists v.
  - intros x t e1 e2 IH1 IH2 Γ sup e' sup' H Hi. simpl in H.
    destruct (take (NVar x) sup) as [[nx sup1]|] eqn:E1; [|done]. simpl in H.
    destruct (fr Γ e1 sup1) as [[e1' sup2]|] eqn:E2; [|done]. simpl in H.
    destruct (fr _ e2 sup2) as [[e2' sup3]|] eqn:E3; [|done]. simpl in H. injection H as <- <-.
    apply take_Some in E1 as [-> Hs].
    destruct (FrInv_take _ _ _ _ _ Hi Hs) as [Hi1 Hi2].
    destruct (proj1 fr_spec e1 Γ sup1 e1' sup2 E2) as (u1 & -> & _).
    simpl. rewrite as_var_sort by done. split_and!.
    + eapply FrInv_lty; [done|]. intros n Hn. cbn [expr_names pat_names]. right. apply elem_of_app. by left.
    + apply (IH1 Γ (u1 ++ sup2) e1' sup2 E2). eapply FrInv_sub; [done|]. intros n Hn. cbn [expr_names pat_names]. set_solver.
    + apply (IH2 _ _ _ _ E3).
      assert (Hi2' : FrInv ((NVar x, nx) :: Γ) (expr_names e2) (u1 ++ sup2))
        by (eapply FrInv_sub; [exact Hi2|]; intros n Hn; cbn [expr_names]; set_solver).
      eapply (FrInv_after _ _ _ u1); [exact Hi2'| |done|].
      * by destruct Hi2' as [HS _].
      * destruct Hi2' as [_ [Hnd _]]. simpl in *. apply NoDup_cons in Hnd as [Hn1 Hnd]. constructor.
        -- intros Hin. apply Hn1. rewrite elem_of_app in Hin |- *. set_solver.
        -- by apply NoDup_drop_mid in Hnd.
  - intros l le e0 IH Γ sup e' sup' H Hi. simpl in H.
    destruct (take _ sup) as [[na sup1]|] eqn:E1; [|done]. simpl in H.
    destruct (fr _ e0 sup1) as [[e0' sup2]|] eqn:E2; [|done]. simpl in H. injection H as <- <-.
    apply take_Some in E1 as [-> Hs]. destruct (FrInv_take _ _ _ _ _ Hi Hs) as [_ Hi2].
    simpl. rewrite as_atom_sort by done. split_and!.
    + eapply FrInv_pos; [done|]. simpl. set_solver.
    + eapply FrInv_le; [done|]. intros n Hn. cbn [expr_names pat_names]. set_solver.
    + apply (IH _ _ _ _ E2). eapply FrInv_sub; [done|]. intros n Hn. cbn [expr_names pat_names]. set_solver.
  - intros R τ e0 IH Γ sup e' sup' H Hi. simpl in H.
    destruct (take _ sup) as [[nr sup1]|] eqn:E1; [|done]. simpl in H.
    destruct (fr _ e0 sup1) as [[e0' sup2]|] eqn:E2; [|done]. simpl in H. injection H as <- <-.
    apply take_Some in E1 as [-> Hs]. destruct (FrInv_take _ _ _ _ _ Hi Hs) as [_ Hi2].
    simpl. rewrite as_region_sort by done. split; [done|].
    apply (IH _ _ _ _ E2). eapply FrInv_sub; [done|]. intros n Hn. cbn [expr_names pat_names]. set_solver.
  - intros v pats IH Γ sup e' sup' H Hi. simpl in H.
    destruct ((fix go (ps : list Pat) (s : list Name) : option (list Pat * list Name) :=
           match ps with
           | [] => Some ([], s)
           | p :: ps' => '(p', s1) ← fr_pat Γ p s; '(ps'', s2) ← go ps' s1; Some (p' :: ps'', s2)
           end) pats sup) as [[pats' sup1]|] eqn:E; [|done]. simpl in H. injection H as <- <-.
    simpl. split.
    + eapply FrInv_val; [done|]. intros n Hn. cbn [expr_names pat_names]. apply elem_of_app. by left.
    + assert (Hi' : FrInv Γ (mjoin (List.map pat_names pats)) sup).
      { eapply FrInv_sub; [done|]. intros n Hn. cbn [expr_names pat_names]. apply elem_of_app. by right. }
      clear Hi. revert sup pats' E Hi'. induction IH as [|p ps IHp _ IHps]; intros sup pats' E Hi.
      * by injection E as <- <-.
      * destruct (fr_pat Γ p sup) as [[p' s1]|] eqn:Ep; [|done]. simpl in E.
        destruct (_ ps s1) as [[ps'' s2]|] eqn:Eps; [|done]. simpl in E. injection E as <- <-.
        destruct (proj2 fr_spec p Γ sup p' s1 Ep) as (u1 & -> & _).
        split.
        -- apply (IHp _ _ _ _ Ep). eapply FrInv_sub; [done|]. intros n Hn. cbn [expr_names pat_names]. set_solver.
        -- apply (IHps s1 ps'' Eps). destruct Hi as (HS & Hnd & Hav). split_and!; [done| |].
           ++ by apply NoDup_drop_mid in Hnd.
           ++ intros n Hn Hn'. apply (Hav n); [cbn [expr_names]; set_solver|]. rewrite elem_of_app in Hn' |- *. set_solver.
  - intros K bs e0 IH Γ sup p' sup' H Hi. simpl in H.
    destruct (fr_binders Γ bs sup) as [[[bs' P] sup1]|] eqn:E1; [|done]. simpl in H.
    destruct (fr _ e0 sup1) as [[e0' sup2]|] eqn:E2; [|done]. simpl in H. injection H as <- <-.
    destruct (fr_binders_spec _ _ _ _ _ _ E1) as (u1 & -> & Hs1 & Hb1 & Hl & -> & HF).
    assert (Hreg : ∀ b, b ∈ bs → NRegion (pos_region (loc_pos (lty_loc b.2))) ∈ pat_names (PClause K bs e0)).
    { intros b Hb. cbn [pat_names]. apply elem_of_app. left. apply elem_of_mjoin_fmap. exists b.
      split; [done|]. unfold lty_names, loc_names, pos_names. set_solver. }
    assert (Hp : (binder_pairs bs bs').*2 ++ Γ.*2 ++ sup1 ≡ₚ Γ.*2 ++ bnames bs' ++ sup1).
    { rewrite binder_pairs_rights by done. by rewrite !app_assoc, (Permutation_app_comm (bnames bs') (Γ.*2)). }
    simpl. split_and!; [done| |].
    + by eapply Forall2_alpha_binders.
    + apply (IH _ _ _ _ E2). destruct Hi as (HS & Hnd & Hav). split_and!.
      * apply Forall_app. split; [apply binder_pairs_SortOK|done].
      * rewrite fmap_app, <-app_assoc, Hp, Hb1. done.
      * intros n Hn Hn'. apply (Hav n); [cbn [pat_names]; apply elem_of_app; by right|].
        rewrite fmap_app, <-app_assoc, Hp, Hb1 in Hn'. done.
Qed.

Corollary freshen_alpha sup e e' :
  freshen sup e = Some e' → NoDup sup → (∀ n, n ∈ expr_names e → n ∉ sup) → alpha [] e e'.
Proof.
  unfold freshen. destruct (fr [] e sup) as [[e0 [|]]|] eqn:E; intros H Hnd Hav; try done. injection H as <-.
  apply (proj1 fr_alpha e [] sup e0 [] E). split_and!; [constructor|done|done].
Qed.

(** ** α-equivalence: symmetry and free occurrences *)

Definition swap (Γ : Ren) : Ren := (λ ab : Name * Name, (ab.2, ab.1)) <$> Γ.

Lemma alpha_name_sym Γ n1 n2 : alpha_name Γ n1 n2 → alpha_name (swap Γ) n2 n1.
Proof.
  revert n1 n2. induction Γ as [|[a b] Γ IH]; intros n1 n2; simpl; [done|].
  destruct (decide (a = n1)) as [->|Hne]; intros H.
  - subst. by rewrite decide_True.
  - destruct H as [Hb H]. rewrite decide_False by done. split; [done|]. by apply IH.
Qed.

Lemma binder_pairs_swap bs1 bs2 : length bs1 = length bs2 → binder_pairs bs2 bs1 = swap (binder_pairs bs1 bs2).
Proof.
  revert bs2. induction bs1 as [|[x1 t1] bs1 IH]; intros [|[x2 t2] bs2] Hl; simpl in *; try done; try lia.
  unfold swap in *. rewrite fmap_app, IH by lia. done.
Qed.

Lemma swap_app Γ1 Γ2 : swap (Γ1 ++ Γ2) = swap Γ1 ++ swap Γ2.
Proof. apply fmap_app. Qed.

Lemma alpha_loc_sym Γ l1 l2 : alpha_loc Γ l1 l2 → alpha_loc (swap Γ) l2 l1.
Proof. intros (H1 & H2 & H3). split; [by apply alpha_name_sym|split; [by apply alpha_name_sym|done]]. Qed.
Lemma alpha_pos_sym Γ ρ1 ρ2 : alpha_pos Γ ρ1 ρ2 → alpha_pos (swap Γ) ρ2 ρ1.
Proof. intros (H1 & H2). split; [by apply alpha_name_sym|done]. Qed.
Lemma alpha_lty_sym Γ t1 t2 : alpha_lty Γ t1 t2 → alpha_lty (swap Γ) t2 t1.
Proof. intros (H1 & H2). split; [done|by apply alpha_loc_sym]. Qed.
Lemma alpha_val_sym Γ v1 v2 : alpha_val Γ v1 v2 → alpha_val (swap Γ) v2 v1.
Proof. destruct v1, v2; simpl; try done; [apply alpha_name_sym|apply alpha_loc_sym]. Qed.
Lemma alpha_le_sym Γ le1 le2 : alpha_le Γ le1 le2 → alpha_le (swap Γ) le2 le1.
Proof.
  destruct le1, le2; simpl; try done.
  - intros [H ->]. split; [by apply alpha_name_sym|done].
  - intros [H ->]. split; [by apply alpha_loc_sym|done].
  - apply alpha_lty_sym.
  - intros (H1 & -> & -> & H2). split_and!; [by apply alpha_loc_sym|done|done|by apply alpha_lty_sym].
Qed.

Lemma Forall2_flip_impl {A} (R1 R2 : A → A → Prop) l1 l2 :
  (∀ x y, R1 x y → R2 y x) → Forall2 R1 l1 l2 → Forall2 R2 l2 l1.
Proof. intros H HF. induction HF; constructor; auto. Qed.

Theorem alpha_sym :
  (∀ e1 Γ e2, alpha Γ e1 e2 → alpha (swap Γ) e2 e1) ∧ (∀ p1 Γ p2, alpha_pat Γ p1 p2 → alpha_pat (swap Γ) p2 p1).
Proof.
  apply (Expr_mutind (λ e1, ∀ Γ e2, alpha Γ e1 e2 → alpha (swap Γ) e2 e1)
    (λ p1, ∀ Γ p2, alpha_pat Γ p1 p2 → alpha_pat (swap Γ) p2 p1)).
  - intros v Γ [] H; simpl in *; try done. by apply alpha_val_sym.
  - intros f locs args Γ [] H; simpl in *; try done. destruct H as (-> & H1 & H2). split_and!; [done| |].
    + eapply Forall2_flip_impl; [|exact H1]. apply alpha_loc_sym.
    + eapply Forall2_flip_impl; [|exact H2]. apply alpha_val_sym.
  - intros K l args Γ [] H; simpl in *; try done. destruct H as (-> & H1 & H2). split_and!; [done|by apply alpha_loc_sym|].
    eapply Forall2_flip_impl; [|exact H2]. apply alpha_val_sym.
  - intros x t e1 e2 IH1 IH2 Γ [] H; simpl in *; try done. destruct H as (Ht & H1 & H2).
    split_and!; [by apply alpha_lty_sym|by apply IH1|]. by apply (IH2 ((NVar x, NVar _) :: Γ)).
  - intros l le e IH Γ [] H; simpl in *; try done. destruct H as (H1 & H2 & H3).
    split_and!; [by apply alpha_pos_sym|by apply alpha_le_sym|]. by apply (IH ((NAtom _, NAtom _) :: Γ)).
  - intros R τ e IH Γ [] H; simpl in *; try done. destruct H as (-> & H). split; [done|].
    by apply (IH ((NRegion _, NRegion _) :: Γ)).
  - intros v pats IH Γ [] H; simpl in *; try done. destruct H as [Hv H]. split; [by apply alpha_val_sym|].
    revert pats0 H. induction IH as [|p ps IHp _ IHps]; intros [|p' ps'] H; simpl in *; try done.
    destruct H as [Hp Hps]. split; [by apply IHp|by apply IHps].
  - intros K bs e IH Γ [K' bs' e'] H; simpl in *. destruct H as (-> & HF & H). split_and!; [done| |].
    + eapply Forall2_flip_impl; [|exact HF]. intros b1 b2 [Hty Hp]. split; [done|by apply alpha_pos_sym].
    + rewrite binder_pairs_swap by (by eapply Forall2_length). rewrite <-swap_app. by apply IH.
Qed.

Lemma alpha_name_app_l P Γ n1 n2 :
  n1 ∉ P.*1 → alpha_name (P ++ Γ) n1 n2 → n2 ∉ P.*2 ∧ alpha_name Γ n1 n2.
Proof.
  induction P as [|[a b] P IH]; simpl; [intros _ H; split; [set_solver|done]|]. intros Hn. destruct (decide (a = n1)) as [->|Hne]; [set_solver|].
  intros [Hb H]. destruct (IH ltac:(set_solver) H) as [H1 H2]. split; [set_solver|done].
Qed.

Lemma binder_pairs_lefts bs1 bs2 : length bs1 = length bs2 → (binder_pairs bs1 bs2).*1 ≡ₚ bnames bs1.
Proof.
  revert bs2. induction bs1 as [|[x t] bs IH]; intros [|[x' t'] bs'] Hl; simpl in *; try done; try lia.
  rewrite fmap_app, IH by lia. simpl. rewrite bnames_cons. simpl.
  rewrite (Permutation_app_comm _ [NAtom _; NVar _]). simpl. by rewrite perm_swap.
Qed.

Lemma alpha_val_names Γ v1 v2 n1 : alpha_val Γ v1 v2 → n1 ∈ val_names v1 → ∃ n2, n2 ∈ val_names v2 ∧ alpha_name Γ n1 n2.
Proof.
  destruct v1 as [x1|l1], v2 as [x2|l2]; simpl; try done.
  - intros H ->%elem_of_list_singleton. exists (NVar x2). split; [set_solver|done].
  - intros (Ha & Hr & _) Hn. unfold loc_names, pos_names in Hn. apply elem_of_cons in Hn as [->|Hn].
    + exists (NAtom (loc_atom l2)). split; [unfold loc_names; set_solver|done].
    + apply elem_of_list_singleton in Hn as ->. exists (NRegion (pos_region (loc_pos l2))).
      split; [unfold loc_names, pos_names; set_solver|done].
Qed.

Lemma alpha_loc_names Γ l1 l2 n1 : alpha_loc Γ l1 l2 → n1 ∈ loc_names l1 → ∃ n2, n2 ∈ loc_names l2 ∧ alpha_name Γ n1 n2.
Proof. intros H. by apply (alpha_val_names Γ (VLoc l1) (VLoc l2)). Qed.

Lemma alpha_vals_names Γ vs1 vs2 n1 :
  Forall2 (alpha_val Γ) vs1 vs2 → n1 ∈ mjoin (val_names <$> vs1) →
  ∃ n2, n2 ∈ mjoin (val_names <$> vs2) ∧ alpha_name Γ n1 n2.
Proof.
  intros HF. induction HF as [|v1 v2 vs1 vs2 Hv _ IH]; [simpl; set_solver|].
  change (mjoin (val_names <$> v1 :: vs1)) with (val_names v1 ++ mjoin (val_names <$> vs1)).
  change (mjoin (val_names <$> v2 :: vs2)) with (val_names v2 ++ mjoin (val_names <$> vs2)).
  rewrite elem_of_app. intros [Hn|Hn].
  - destruct (alpha_val_names _ _ _ _ Hv Hn) as (n2 & ? & ?). exists n2. split; [apply elem_of_app; by left|done].
  - destruct (IH Hn) as (n2 & ? & ?). exists n2. split; [apply elem_of_app; by right|done].
Qed.

Lemma alpha_locs_names Γ ls1 ls2 n1 :
  Forall2 (alpha_loc Γ) ls1 ls2 → n1 ∈ mjoin (loc_names <$> ls1) →
  ∃ n2, n2 ∈ mjoin (loc_names <$> ls2) ∧ alpha_name Γ n1 n2.
Proof.
  intros HF. induction HF as [|l1 l2 ls1 ls2 Hl _ IH]; [simpl; set_solver|].
  change (mjoin (loc_names <$> l1 :: ls1)) with (loc_names l1 ++ mjoin (loc_names <$> ls1)).
  change (mjoin (loc_names <$> l2 :: ls2)) with (loc_names l2 ++ mjoin (loc_names <$> ls2)).
  rewrite elem_of_app. intros [Hn|Hn].
  - destruct (alpha_loc_names _ _ _ _ Hl Hn) as (n2 & ? & ?). exists n2. split; [apply elem_of_app; by left|done].
  - destruct (IH Hn) as (n2 & ? & ?). exists n2. split; [apply elem_of_app; by right|done].
Qed.

Lemma alpha_le_names Γ le1 le2 n1 : alpha_le Γ le1 le2 → n1 ∈ locexpr_names le1 → ∃ n2, n2 ∈ locexpr_names le2 ∧ alpha_name Γ n1 n2.
Proof.
  destruct le1, le2; cbn [locexpr_names alpha_le]; try done.
  - intros [H _] ->%elem_of_list_singleton. eexists. split; [by left|done].
  - intros [H _]. by apply alpha_loc_names.
  - intros [_ H]. by apply alpha_loc_names.
  - intros (H1 & _ & _ & [_ H2]). unfold lty_names. rewrite elem_of_app. intros [Hn|Hn].
    + destruct (alpha_loc_names _ _ _ _ H1 Hn) as (n2 & ? & ?). exists n2. split; [apply elem_of_app; by left|done].
    + destruct (alpha_loc_names _ _ _ _ H2 Hn) as (n2 & ? & ?). exists n2. split; [apply elem_of_app; by right|done].
Qed.

Theorem alpha_FreeIn :
  (∀ e1 Γ e2 n1, alpha Γ e1 e2 → FreeIn n1 e1 → ∃ n2, FreeIn n2 e2 ∧ alpha_name Γ n1 n2) ∧
  (∀ p1 Γ p2 n1, alpha_pat Γ p1 p2 → FreeInPat n1 p1 → ∃ n2, FreeInPat n2 p2 ∧ alpha_name Γ n1 n2).
Proof.
  apply (Expr_mutind (λ e1, ∀ Γ e2 n1, alpha Γ e1 e2 → FreeIn n1 e1 → ∃ n2, FreeIn n2 e2 ∧ alpha_name Γ n1 n2)
    (λ p1, ∀ Γ p2 n1, alpha_pat Γ p1 p2 → FreeInPat n1 p1 → ∃ n2, FreeInPat n2 p2 ∧ alpha_name Γ n1 n2)).
  - intros v Γ [] n1 H Hf; simpl in *; try done. by apply (alpha_val_names Γ v).
  - intros f locs args Γ [] n1 H Hf; simpl in *; try done. destruct H as (_ & H1 & H2). destruct Hf as [Hf|Hf].
    + destruct (alpha_locs_names _ _ _ _ H1 Hf) as (n2 & ? & ?). exists n2. split; [by left|done].
    + destruct (alpha_vals_names _ _ _ _ H2 Hf) as (n2 & ? & ?). exists n2. split; [by right|done].
  - intros K l args Γ [] n1 H Hf; simpl in *; try done. destruct H as (_ & H1 & H2). destruct Hf as [Hf|Hf].
    + destruct (alpha_loc_names _ _ _ _ H1 Hf) as (n2 & ? & ?). exists n2. split; [by left|done].
    + destruct (alpha_vals_names _ _ _ _ H2 Hf) as (n2 & ? & ?). exists n2. split; [by right|done].
  - intros x t e1 e2 IH1 IH2 Γ [] n1 H Hf; simpl in *; try done. destruct H as ((_ & Ht) & H1 & H2).
    destruct Hf as [Hf|[Hf|[Hf Hne]]].
    + destruct (alpha_loc_names _ _ _ _ Ht Hf) as (n2 & ? & ?). exists n2. split; [by left|done].
    + destruct (IH1 _ _ _ H1 Hf) as (n2 & ? & ?). exists n2. split; [by right; left|done].
    + destruct (IH2 _ _ _ H2 Hf) as (n2 & Hf2 & Ha). simpl in Ha. rewrite decide_False in Ha by done.
      destruct Ha as [Hb Ha]. exists n2. split; [right; right; split; [done|congruence]|done].
  - intros l le e IH Γ [] n1 H Hf; simpl in *; try done. destruct H as ((Hr & _) & Hle & H). destruct Hf as [->|[Hf|[Hf Hne]]].
    + eexists. split; [by left|done].
    + destruct (alpha_le_names _ _ _ _ Hle Hf) as (n2 & ? & ?). exists n2. split; [by right; left|done].
    + destruct (IH _ _ _ H Hf) as (n2 & Hf2 & Ha). simpl in Ha. rewrite decide_False in Ha by done.
      destruct Ha as [Hb Ha]. exists n2. split; [right; right; split; [done|congruence]|done].
  - intros R τ e IH Γ [] n1 H Hf; simpl in *; try done. destruct H as (_ & H). destruct Hf as [Hf Hne].
    destruct (IH _ _ _ H Hf) as (n2 & Hf2 & Ha). simpl in Ha. rewrite decide_False in Ha by done.
    destruct Ha as [Hb Ha]. exists n2. split; [split; [done|congruence]|done].
  - intros v pats IH Γ [] n1 H Hf; simpl in *; try done. destruct H as [Hv H]. destruct Hf as [Hf|Hf].
    + destruct (alpha_val_names _ _ _ _ Hv Hf) as (n2 & ? & ?). exists n2. split; [by left|done].
    + revert pats0 H Hf. induction IH as [|p ps IHp _ IHps]; intros [|p' ps'] H Hf; simpl in *; try done.
      destruct H as [Hp Hps]. destruct Hf as [Hf|Hf].
      * destruct (IHp _ _ _ Hp Hf) as (n2 & ? & ?). exists n2. split; [right; by left|done].
      * destruct (IHps ps' Hps Hf) as (n2 & Hf2 & ?). exists n2. split; [|done].
        destruct Hf2 as [Hf2|Hf2]; [by left|right; by right].
  - intros K bs e IH Γ [K' bs' e'] n1 H Hf; simpl in *. destruct H as (_ & HF & H).
    pose proof (Forall2_length _ _ _ HF) as Hl. destruct Hf as [(b & Hb & ->)|[Hf Hnb]].
    + apply elem_of_list_lookup_1 in Hb as [i Hi]. destruct (Forall2_lookup_l _ _ _ _ _ HF Hi) as (b' & Hi' & _ & Hr & _).
      exists (NRegion (pos_region (loc_pos (lty_loc b'.2)))). split; [|done].
      left. exists b'. split; [by eapply elem_of_list_lookup_2|done].
    + destruct (IH _ _ _ H Hf) as (n2 & Hf2 & Ha).
      assert (Hn1 : n1 ∉ (binder_pairs bs bs').*1).
      { rewrite binder_pairs_lefts by done. unfold bnames. rewrite elem_of_mjoin_fmap. intros (b & Hb & Hn).
        destruct (Hnb b Hb) as [H1 H2]. set_solver. }
      destruct (alpha_name_app_l _ _ _ _ Hn1 Ha) as [Hn2 Ha']. exists n2. split; [|done].
      right. split; [done|]. intros b' Hb'. rewrite binder_pairs_rights in Hn2 by done.
      unfold bnames in Hn2. rewrite elem_of_mjoin_fmap in Hn2. split; intros ->; apply Hn2; exists b'; set_solver.
Qed.

(** Freshen keeps exactly the free occurrences of its input. *)
Corollary freshen_free sup e e' n :
  freshen sup e = Some e' → NoDup sup → (∀ n, n ∈ expr_names e → n ∉ sup) → FreeIn n e ↔ FreeIn n e'.
Proof.
  intros H Hnd Hav. pose proof (freshen_alpha _ _ _ H Hnd Hav) as Ha. split; intros Hf.
  - by destruct (proj1 alpha_FreeIn e [] e' n Ha Hf) as (n2 & Hf2 & ->).
  - apply (proj1 alpha_sym) in Ha. by destruct (proj1 alpha_FreeIn e' [] e n Ha Hf) as (n2 & Hf2 & ->).
Qed.

(** ** Lexical renaming *)

Lemma lookup_shadow_in ns Γ n : n ∈ ns → ren_lookup (shadow ns Γ) n = n.
Proof.
  intros Hn. induction Γ as [|[a b] Γ IH]; [done|]. unfold shadow in *. rewrite filter_cons.
  destruct (decide ((a, b).1 ∉ ns)) as [Ha|Ha]; simpl in *; [|done].
  rewrite decide_False; [done|]. intros ->. done.
Qed.

Lemma lookup_shadow_out ns Γ n : n ∉ ns → ren_lookup (shadow ns Γ) n = ren_lookup Γ n.
Proof.
  intros Hn. induction Γ as [|[a b] Γ IH]; [done|]. unfold shadow in *. rewrite filter_cons. simpl.
  destruct (decide (a ∉ ns)) as [Ha|Ha]; simpl.
  - destruct (decide (a = n)); [done|]. done.
  - rewrite decide_False; [done|]. intros ->. done.
Qed.

Lemma shadow_SortOK ns Γ : SortOK Γ → SortOK (shadow ns Γ).
Proof.
  unfold SortOK. intros H. apply Forall_forall. intros ab [_ Hab]%elem_of_list_filter.
  rewrite Forall_forall in H. by apply H.
Qed.

Lemma shadow_rights ns Γ : (shadow ns Γ).*2 ⊆ Γ.*2.
Proof. intros n. unfold shadow. rewrite !elem_of_list_fmap. intros ([a b] & -> & [_ Hab]%elem_of_list_filter). by exists (a, b). Qed.

Lemma rn_binders_calls :
  (∀ e Γ, expr_binders (rn Γ e) = expr_binders e ∧ expr_calls (rn Γ e) = expr_calls e) ∧
  (∀ p Γ, pat_binders_names (rn_pat Γ p) = pat_binders_names p ∧ pat_calls (rn_pat Γ p) = pat_calls p).
Proof.
  apply (Expr_mutind (λ e, ∀ Γ, expr_binders (rn Γ e) = expr_binders e ∧ expr_calls (rn Γ e) = expr_calls e)
    (λ p, ∀ Γ, pat_binders_names (rn_pat Γ p) = pat_binders_names p ∧ pat_calls (rn_pat Γ p) = pat_calls p));
    simpl; try done.
  - intros x t e1 e2 IH1 IH2 Γ. destruct (IH1 Γ) as [-> ->], (IH2 (shadow [NVar x] Γ)) as [-> ->]. done.
  - intros l le e IH Γ. by destruct (IH (shadow [NAtom (loc_atom l)] Γ)) as [-> ->].
  - intros R τ e IH Γ. by destruct (IH (shadow [NRegion R] Γ)) as [-> ->].
  - intros v pats IH Γ. induction IH as [|p ps IHp _ IHps]; simpl; [done|]. destruct (IHp Γ) as [-> ->], IHps as [-> ->]. done.
  - intros K bs e IH Γ. destruct (IH (shadow (binder_names bs) Γ)) as [-> ->]. split; [|done]. f_equal.
    rewrite <-list_fmap_compose. f_equal.
Qed.

Lemma ren_loc_names_d Γ l n : SortOK Γ → n ∈ loc_names (ren_loc Γ l) → ∃ n0, n0 ∈ loc_names l ∧ n = ren_lookup Γ n0.
Proof.
  intros HS H. unfold loc_names, pos_names, ren_loc, ren_pos in H. simpl in H.
  rewrite ren_atom_name, ren_region_name in H by done.
  apply elem_of_cons in H as [->|H]; [exists (NAtom (loc_atom l)); split; [unfold loc_names; set_solver|done]|].
  apply elem_of_list_singleton in H as ->. exists (NRegion (pos_region (loc_pos l))).
  split; [unfold loc_names, pos_names; set_solver|done].
Qed.

Lemma ren_loc_names_a Γ l n0 : SortOK Γ → n0 ∈ loc_names l → ren_lookup Γ n0 ∈ loc_names (ren_loc Γ l).
Proof.
  intros HS H. unfold loc_names, pos_names, ren_loc, ren_pos. simpl. rewrite ren_atom_name, ren_region_name by done.
  unfold loc_names, pos_names in H. apply elem_of_cons in H as [->|H]; [by left|].
  apply elem_of_list_singleton in H as ->. right. by left.
Qed.

Lemma ren_val_names_d Γ v n : SortOK Γ → n ∈ val_names (ren_val Γ v) → ∃ n0, n0 ∈ val_names v ∧ n = ren_lookup Γ n0.
Proof.
  intros HS. destruct v as [x|l]; simpl; [|by apply ren_loc_names_d].
  rewrite ren_var_name by done. intros ->%elem_of_list_singleton. eexists. split; [by left|done].
Qed.

Lemma ren_val_names_a Γ v n0 : SortOK Γ → n0 ∈ val_names v → ren_lookup Γ n0 ∈ val_names (ren_val Γ v).
Proof.
  intros HS. destruct v as [x|l]; simpl; [|by apply ren_loc_names_a].
  rewrite ren_var_name by done. intros ->%elem_of_list_singleton. by left.
Qed.

Lemma ren_le_names_d Γ le n : SortOK Γ → n ∈ locexpr_names (ren_le Γ le) → ∃ n0, n0 ∈ locexpr_names le ∧ n = ren_lookup Γ n0.
Proof.
  intros HS. destruct le as [R τ|l K|t|l K j t]; cbn [ren_le locexpr_names].
  - rewrite ren_region_name by done. intros ->%elem_of_list_singleton. eexists. split; [by left|done].
  - by apply ren_loc_names_d.
  - by apply ren_loc_names_d.
  - unfold lty_names. rewrite elem_of_app. intros [H|H].
    + destruct (ren_loc_names_d Γ l n HS H) as (n0 & ? & ?). exists n0. split; [apply elem_of_app; by left|done].
    + destruct (ren_loc_names_d Γ (lty_loc t) n HS H) as (n0 & ? & ?). exists n0. split; [apply elem_of_app; by right|done].
Qed.

Lemma ren_le_names_a Γ le n0 : SortOK Γ → n0 ∈ locexpr_names le → ren_lookup Γ n0 ∈ locexpr_names (ren_le Γ le).
Proof.
  intros HS. destruct le as [R τ|l K|t|l K j t]; cbn [ren_le locexpr_names].
  - rewrite ren_region_name by done. intros ->%elem_of_list_singleton. by left.
  - by apply ren_loc_names_a.
  - by apply ren_loc_names_a.
  - unfold lty_names. rewrite !elem_of_app. intros [H|H]; [left|right]; by apply ren_loc_names_a.
Qed.

Lemma ren_mjoin_d {A} (f : A → list Name) (g : A → A) Γ (xs : list A) n :
  (∀ x n, n ∈ f (g x) → ∃ n0, n0 ∈ f x ∧ n = ren_lookup Γ n0) →
  n ∈ mjoin (f <$> (g <$> xs)) → ∃ n0, n0 ∈ mjoin (f <$> xs) ∧ n = ren_lookup Γ n0.
Proof.
  intros H. rewrite elem_of_mjoin_fmap. intros (y & (x & -> & Hx)%elem_of_list_fmap & Hn).
  destruct (H x n Hn) as (n0 & ? & ?). exists n0. split; [apply elem_of_mjoin_fmap; by exists x|done].
Qed.

Lemma ren_mjoin_a {A} (f : A → list Name) (g : A → A) Γ (xs : list A) n0 :
  (∀ x n0, n0 ∈ f x → ren_lookup Γ n0 ∈ f (g x)) →
  n0 ∈ mjoin (f <$> xs) → ren_lookup Γ n0 ∈ mjoin (f <$> (g <$> xs)).
Proof.
  intros H. rewrite !elem_of_mjoin_fmap. intros (x & Hx & Hn). exists (g x). split; [apply elem_of_list_fmap; by exists x|by apply H].
Qed.

(** Every free occurrence of [rn Γ e] is the renaming of one of [e]. *)
Theorem rn_FreeIn_d :
  (∀ e Γ n, SortOK Γ → FreeIn n (rn Γ e) → ∃ n0, FreeIn n0 e ∧ n = ren_lookup Γ n0) ∧
  (∀ p Γ n, SortOK Γ → FreeInPat n (rn_pat Γ p) → ∃ n0, FreeInPat n0 p ∧ n = ren_lookup Γ n0).
Proof.
  apply (Expr_mutind (λ e, ∀ Γ n, SortOK Γ → FreeIn n (rn Γ e) → ∃ n0, FreeIn n0 e ∧ n = ren_lookup Γ n0)
    (λ p, ∀ Γ n, SortOK Γ → FreeInPat n (rn_pat Γ p) → ∃ n0, FreeInPat n0 p ∧ n = ren_lookup Γ n0)).
  - intros v Γ n HS H. by apply (ren_val_names_d Γ v n HS).
  - intros f locs args Γ n HS [H|H].
    + destruct (ren_mjoin_d loc_names (ren_loc Γ) Γ locs n (λ x n, ren_loc_names_d Γ x n HS) H) as (n0 & ? & ?).
      exists n0. split; [by left|done].
    + destruct (ren_mjoin_d val_names (ren_val Γ) Γ args n (λ x n, ren_val_names_d Γ x n HS) H) as (n0 & ? & ?).
      exists n0. split; [by right|done].
  - intros K l args Γ n HS [H|H].
    + destruct (ren_loc_names_d Γ l n HS H) as (n0 & ? & ?). exists n0. split; [by left|done].
    + destruct (ren_mjoin_d val_names (ren_val Γ) Γ args n (λ x n, ren_val_names_d Γ x n HS) H) as (n0 & ? & ?).
      exists n0. split; [by right|done].
  - intros x t e1 e2 IH1 IH2 Γ n HS [H|[H|[H Hne]]].
    + destruct (ren_loc_names_d Γ (lty_loc t) n HS H) as (n0 & ? & ?). exists n0. split; [by left|done].
    + destruct (IH1 Γ n HS H) as (n0 & ? & ?). exists n0. split; [by right; left|done].
    + destruct (IH2 _ n (shadow_SortOK _ _ HS) H) as (n0 & Hf & ->).
      destruct (decide (n0 = NVar x)) as [->|Hn0]; [by rewrite lookup_shadow_in in Hne by set_solver|].
      rewrite lookup_shadow_out by set_solver. exists n0. split; [right; right; by split|done].
  - intros l le e IH Γ n HS [H|[H|[H Hne]]].
    + subst. exists (NRegion (pos_region (loc_pos l))). split; [by left|]. simpl. by rewrite ren_region_name.
    + destruct (ren_le_names_d Γ le n HS H) as (n0 & ? & ?). exists n0. split; [by right; left|done].
    + destruct (IH _ n (shadow_SortOK _ _ HS) H) as (n0 & Hf & ->). simpl in Hne.
      destruct (decide (n0 = NAtom (loc_atom l))) as [->|Hn0]; [by rewrite lookup_shadow_in in Hne by set_solver|].
      rewrite lookup_shadow_out by set_solver. exists n0. split; [right; right; by split|done].
  - intros R τ e IH Γ n HS [H Hne]. destruct (IH _ n (shadow_SortOK _ _ HS) H) as (n0 & Hf & ->).
    destruct (decide (n0 = NRegion R)) as [->|Hn0]; [by rewrite lookup_shadow_in in Hne by set_solver|].
    rewrite lookup_shadow_out by set_solver. exists n0. split; [by split|done].
  - intros v pats IH Γ n HS [H|H].
    + destruct (ren_val_names_d Γ v n HS H) as (n0 & ? & ?). exists n0. split; [by left|done].
    + induction IH as [|p ps IHp _ IHps]; simpl in *; [done|]. destruct H as [H|H].
      * destruct (IHp Γ n HS H) as (n0 & ? & ?). exists n0. split; [right; by left|done].
      * destruct (IHps H) as (n0 & [Hf|Hf] & ?); exists n0; (split; [|done]); [by left|right; by right].
  - intros K bs e IH Γ n HS [(b & Hb & ->)|[H Hnb]].
    + apply elem_of_list_fmap in Hb as (b0 & -> & Hb0). exists (NRegion (pos_region (loc_pos (lty_loc b0.2)))).
      split; [left; by exists b0|]. simpl. by rewrite ren_region_name.
    + destruct (IH _ n (shadow_SortOK _ _ HS) H) as (n0 & Hf & ->).
      destruct (decide (n0 ∈ binder_names bs)) as [Hin|Hout].
      * exfalso. rewrite lookup_shadow_in in Hnb by done. unfold binder_names in Hin.
        apply elem_of_mjoin_fmap in Hin as (b & Hb & Hn0).
        destruct (Hnb (rn_binder Γ b) ltac:(apply elem_of_list_fmap; by exists b)) as [H1 H2]. simpl in H1, H2. set_solver.
      * rewrite lookup_shadow_out by done. exists n0. split; [|done]. right. split; [done|].
        intros b Hb. split; intros ->; apply Hout; unfold binder_names; apply elem_of_mjoin_fmap; exists b; set_solver.
Qed.

(** Capture-freedom: when no binder of [e] is a target of [Γ], every free
    occurrence of [e] is renamed in [rn Γ e]. *)
Theorem rn_FreeIn_a :
  (∀ e Γ n0, SortOK Γ → (∀ n, n ∈ expr_binders e → n ∉ Γ.*2) → FreeIn n0 e → FreeIn (ren_lookup Γ n0) (rn Γ e)) ∧
  (∀ p Γ n0, SortOK Γ → (∀ n, n ∈ pat_binders_names p → n ∉ Γ.*2) → FreeInPat n0 p →
     FreeInPat (ren_lookup Γ n0) (rn_pat Γ p)).
Proof.
  apply (Expr_mutind
    (λ e, ∀ Γ n0, SortOK Γ → (∀ n, n ∈ expr_binders e → n ∉ Γ.*2) → FreeIn n0 e → FreeIn (ren_lookup Γ n0) (rn Γ e))
    (λ p, ∀ Γ n0, SortOK Γ → (∀ n, n ∈ pat_binders_names p → n ∉ Γ.*2) → FreeInPat n0 p →
       FreeInPat (ren_lookup Γ n0) (rn_pat Γ p))).
  - intros v Γ n0 HS _ H. by apply ren_val_names_a.
  - intros f locs args Γ n0 HS _ [H|H]; [left|right]; eapply ren_mjoin_a; try done; intros x m Hm;
      [by apply ren_loc_names_a|by apply ren_val_names_a].
  - intros K l args Γ n0 HS _ [H|H]; [left; by apply ren_loc_names_a|right].
    eapply ren_mjoin_a; [|done]. intros x m Hm. by apply ren_val_names_a.
  - intros x t e1 e2 IH1 IH2 Γ n0 HS Hb [H|[H|[H Hne]]].
    + left. by apply ren_loc_names_a.
    + right; left. apply IH1; [done| |done]. intros n Hn. apply Hb. simpl. set_solver.
    + right; right. rewrite <-(lookup_shadow_out [NVar x] Γ n0) by set_solver. split.
      * apply IH2; [by apply shadow_SortOK| |done]. intros n Hn Hn'. apply (Hb n); [simpl; set_solver|].
        exact (shadow_rights _ _ _ Hn').
      * rewrite lookup_shadow_out by set_solver. intros Heq.
        destruct (decide (n0 ∈ Γ.*1)) as [Hin|Hout].
        -- (* a renamed occurrence: its target is no binder *)
           assert (Hr : ren_lookup Γ n0 ∈ Γ.*2).
           { clear -Hin. induction Γ as [|[a b] Γ IH]; simpl in *; [set_solver|].
             destruct (decide (a = n0)); [set_solver|]. apply elem_of_cons in Hin as [->|Hin]; [done|]. set_solver. }
           apply (Hb (NVar x)); [simpl; set_solver|]. by rewrite <-Heq.
        -- assert (ren_lookup Γ n0 = n0) as Hid.
           { clear -Hout. induction Γ as [|[a b] Γ IH]; simpl in *; [done|]. rewrite decide_False by set_solver. set_solver. }
           congruence.
  - intros l le e IH Γ n0 HS Hb [->|[H|[H Hne]]].
    + left. simpl. by rewrite ren_region_name.
    + right; left. by apply ren_le_names_a.
    + right; right. rewrite <-(lookup_shadow_out [NAtom (loc_atom l)] Γ n0) by set_solver. split.
      * apply IH; [by apply shadow_SortOK| |done]. intros n Hn Hn'. apply (Hb n); [simpl; set_solver|].
        exact (shadow_rights _ _ _ Hn').
      * rewrite lookup_shadow_out by set_solver. simpl. intros Heq.
        destruct (decide (n0 ∈ Γ.*1)) as [Hin|Hout].
        -- assert (Hr : ren_lookup Γ n0 ∈ Γ.*2).
           { clear -Hin. induction Γ as [|[a b] Γ IH]; simpl in *; [set_solver|].
             destruct (decide (a = n0)); [set_solver|]. apply elem_of_cons in Hin as [->|Hin]; [done|]. set_solver. }
           apply (Hb (NAtom (loc_atom l))); [simpl; set_solver|]. by rewrite <-Heq.
        -- assert (ren_lookup Γ n0 = n0) as Hid.
           { clear -Hout. induction Γ as [|[a b] Γ IH]; simpl in *; [done|]. rewrite decide_False by set_solver. set_solver. }
           congruence.
  - intros R τ e IH Γ n0 HS Hb [H Hne]. rewrite <-(lookup_shadow_out [NRegion R] Γ n0) by set_solver. split.
    + apply IH; [by apply shadow_SortOK| |done]. intros n Hn Hn'. apply (Hb n); [simpl; set_solver|]. exact (shadow_rights _ _ _ Hn').
    + rewrite lookup_shadow_out by set_solver. intros Heq.
      destruct (decide (n0 ∈ Γ.*1)) as [Hin|Hout].
      * assert (Hr : ren_lookup Γ n0 ∈ Γ.*2).
        { clear -Hin. induction Γ as [|[a b] Γ IH]; simpl in *; [set_solver|].
          destruct (decide (a = n0)); [set_solver|]. apply elem_of_cons in Hin as [->|Hin]; [done|]. set_solver. }
        apply (Hb (NRegion R)); [simpl; set_solver|]. by rewrite <-Heq.
      * assert (ren_lookup Γ n0 = n0) as Hid.
        { clear -Hout. induction Γ as [|[a b] Γ IH]; simpl in *; [done|]. rewrite decide_False by set_solver. set_solver. }
        congruence.
  - intros v pats IH Γ n0 HS Hb [H|H]; [left; by apply ren_val_names_a|right].
    induction IH as [|p ps IHp _ IHps]; simpl in *; [done|]. destruct H as [H|H].
    + left. apply IHp; [done| |done]. intros n Hn. apply Hb. set_solver.
    + right. apply IHps; [|done]. intros n Hn. apply Hb. set_solver.
  - intros K bs e IH Γ n0 HS Hb [(b & Hb' & ->)|[H Hnb]].
    + left. exists (rn_binder Γ b). split; [apply elem_of_list_fmap; by exists b|]. simpl. by rewrite ren_region_name.
    + right. assert (Hout : n0 ∉ binder_names bs).
      { unfold binder_names. rewrite elem_of_mjoin_fmap. intros (b & Hbin & Hn0). destruct (Hnb b Hbin). set_solver. }
      rewrite <-(lookup_shadow_out (binder_names bs) Γ n0) by done. split.
      * apply IH; [by apply shadow_SortOK| |done]. intros n Hn Hn'. apply (Hb n); [simpl; set_solver|]. exact (shadow_rights _ _ _ Hn').
      * rewrite lookup_shadow_out by done. intros b' Hb'. apply elem_of_list_fmap in Hb' as (b & -> & Hbin). simpl.
        assert (Hnot : ren_lookup Γ n0 ∉ [NVar b.1; NAtom (loc_atom (lty_loc b.2))]).
        { intros Hin. destruct (decide (n0 ∈ Γ.*1)) as [HinΓ|HoutΓ].
          - assert (Hr : ren_lookup Γ n0 ∈ Γ.*2).
            { clear -HinΓ. induction Γ as [|[a b] Γ IH]; simpl in *; [set_solver|].
              destruct (decide (a = n0)); [set_solver|]. apply elem_of_cons in HinΓ as [->|HinΓ]; [done|]. set_solver. }
            apply (Hb (ren_lookup Γ n0)); [|done]. apply elem_of_app. left. apply elem_of_mjoin_fmap. by exists b.
          - assert (ren_lookup Γ n0 = n0) as Hid.
            { clear -HoutΓ. induction Γ as [|[a b] Γ IH]; simpl in *; [done|]. rewrite decide_False by set_solver. set_solver. }
            rewrite Hid in Hin. destruct (Hnb b Hbin). set_solver. }
        set_solver.
Qed.
