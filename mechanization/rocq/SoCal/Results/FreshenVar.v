(** * Freshen's variable renaming on typing trees

    A tree whose atom and region binders already carry their supply names
    is renamed at its variables by Freshen's own traversal ([vt]). Each
    node is read at a state [(Γ_r, Γ_n, sup)]:
    - [Γ_r] is Freshen's stack at the node: its atom and region pairs are
      identity pairs ([IdAR]);
    - [Γ_n] is the node's new variable environment;
    - [sup] is the supply slice Freshen reaches the node with.

    The node's subject becomes Freshen's output from [Γ_r] and [sup], its
    variable environment [Γ_n]; nothing else changes. The children's
    states follow Freshen's binding order:
    - T-Let's body pushes [(x, n_x)] and reads [Γ_n[n_x ↦ τ̂₁]];
    - a clause pushes its binder pairs and reads [Γ_n] bound at the
      renamed binders;
    - the letlocs and T-LetRegion push their (identity) pairs;
    - a case's clauses take consecutive slices of the supply.

    [TValid_vt]: the renamed tree is valid, under the invariant [VInv]:
    - every variable free at the node and typed in its old environment is
      typed alike in [Γ_n] at its image, read lexically;
    - every entry of [Γ_n] is located in the node's [Σ];
    - the binders are aligned with the supply;
    - the stack's picks and the supply are distinct;
    - the variable picks are fresh for the subject.

    An earlier sibling's binding is not in a later sibling's [Γ_n]: the
    states are built from the parent's, not threaded between siblings. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Syntax Results.Syntax Names Results.Names Envs Results.Envs Traversal Deriv
  Results.Deriv Typing Results.Typing Coherent Results.Coherent Results.OutputAtoms Rename Results.Rename
  Subst CASubst Results.CASubst ValSubst Results.ValSubst Results.SubstVal AtomMap RegionMap Results.AtomMap
  Results.RegionMap Results.AllocDomain Results.FreshenInv.

(** ** Stacks whose atom and region pairs are identities *)

Definition IdAR (Γ : Ren) : Prop := SortOK Γ ∧ ∀ a b, (a, b) ∈ Γ → sort_of a ≠ 2 → a = b.

Lemma IdAR_cons a b Γ : IdAR Γ → sort_of a = sort_of b → (sort_of a ≠ 2 → a = b) → IdAR ((a, b) :: Γ).
Proof.
  intros [HS Hm] Hs Hab. split; [by apply Forall_cons_2|]. intros a' b' [[= -> ->]|Hin]%elem_of_cons Ha; [by apply Hab|].
  by apply Hm.
Qed.

Lemma ren_lookup_id Γ n : IdAR Γ → sort_of n ≠ 2 → ren_lookup Γ n = n.
Proof.
  intros [_ Hm] Hn. induction Γ as [|[a b] Γ IH]; simpl; [done|]. destruct (decide (a = n)) as [->|Hne].
  - symmetry. apply Hm; [by left|done].
  - apply IH. intros a' b' Hin. apply Hm. by right.
Qed.

Lemma ren_atom_id Γ L : IdAR Γ → ren_atom Γ L = L.
Proof. intros H. unfold ren_atom. by rewrite ren_lookup_id. Qed.
Lemma ren_region_id Γ R : IdAR Γ → ren_region Γ R = R.
Proof. intros H. unfold ren_region. by rewrite ren_lookup_id. Qed.
Lemma ren_pos_id Γ ρ : IdAR Γ → ren_pos Γ ρ = ρ.
Proof. intros H. destruct ρ. unfold ren_pos. simpl. by rewrite ren_region_id. Qed.
Lemma ren_loc_id Γ l : IdAR Γ → ren_loc Γ l = l.
Proof. intros H. destruct l. unfold ren_loc. simpl. by rewrite ren_atom_id, ren_pos_id. Qed.
Lemma ren_lty_id Γ t : IdAR Γ → ren_lty Γ t = t.
Proof. intros H. destruct t. unfold ren_lty. simpl. by rewrite ren_loc_id. Qed.
Lemma ren_le_id Γ le : IdAR Γ → ren_le Γ le = le.
Proof. intros H. destruct le; simpl; by rewrite ?ren_region_id, ?ren_loc_id, ?ren_lty_id. Qed.
Lemma ren_locs_id Γ (ls : list Loc) : IdAR Γ → ren_loc Γ <$> ls = ls.
Proof. intros H. rewrite <-(list_fmap_id ls) at 2. apply list_fmap_ext. intros. by apply ren_loc_id. Qed.

(** A lookup is the name itself or a pick. *)
Lemma ren_lookup_cases Γ n : ren_lookup Γ n = n ∨ ren_lookup Γ n ∈ Γ.*2.
Proof.
  induction Γ as [|[a b] Γ IH]; simpl; [by left|]. destruct (decide (a = n)); [right; by left|].
  destruct IH as [H|H]; [by left|right; by right].
Qed.

Lemma ren_var_cases Γ z : SortOK Γ → ren_var Γ z = z ∨ NVar (ren_var Γ z) ∈ Γ.*2.
Proof.
  intros HS. rewrite ren_var_name by done. destruct (ren_lookup_cases Γ (NVar z)) as [H|H]; [|by right].
  left. rewrite <-ren_var_name in H by done. by injection H.
Qed.

Lemma ren_lookup_app_notin (P Γ : Ren) n : n ∉ P.*1 → ren_lookup (P ++ Γ) n = ren_lookup Γ n.
Proof.
  induction P as [|[a b] P IH]; simpl; [done|]. intros Hn. rewrite decide_False by set_solver. apply IH. set_solver.
Qed.

(** ** Binders *)

Lemma bnames_vars bs x : x ∈ bs.*1 → NVar x ∈ bnames bs.
Proof.
  induction bs as [|b bs IH]; simpl; [by intros ?%elem_of_nil|]. rewrite bnames_cons.
  intros [->|Hx]%elem_of_cons; [by left|]. right; right. by apply IH.
Qed.

Lemma bnames_var_inv bs x : NVar x ∈ bnames bs → x ∈ bs.*1.
Proof.
  induction bs as [|b bs IH]; simpl; [by intros ?%elem_of_nil|]. rewrite bnames_cons. simpl.
  intros [[= ->]|[Hx|Hx]%elem_of_cons]%elem_of_cons; [by left|done|right; by apply IH].
Qed.

Lemma bnames_NoDup_vars bs : NoDup (bnames bs) → NoDup bs.*1.
Proof.
  induction bs as [|b bs IH]; simpl; [constructor|]. rewrite bnames_cons. simpl.
  intros (Hn & (Hn' & Hnd)%NoDup_cons)%NoDup_cons. constructor; [|by apply IH].
  intros Hx. apply Hn. right. by apply bnames_vars.
Qed.

Lemma lookup_bind_vars_in Γ bs i z t : NoDup bs.*1 → bs !! i = Some (z, t) → bind_vars Γ bs !! z = Some t.
Proof.
  revert Γ i. induction bs as [|[x0 t0] bs IH]; intros Γ i Hnd Hi; [done|]. simpl in *.
  apply NoDup_cons in Hnd as [Hb Hnd]. destruct i as [|i]; simpl in Hi.
  - injection Hi as -> ->. change (bind_vars (<[z := t]> Γ) bs !! z = Some t).
    rewrite lookup_bind_vars_notin by done. apply lookup_insert.
  - change (bind_vars (<[x0 := t0]> Γ) bs !! z = Some t). by apply (IH _ i).
Qed.

Lemma binder_pairs_keys_var bs bs' z : length bs = length bs' → z ∉ bs.*1 → NVar z ∉ (binder_pairs bs bs').*1.
Proof.
  intros Hl Hz Hin. rewrite binder_pairs_lefts in Hin by done. by apply Hz, bnames_var_inv.
Qed.

Lemma ren_lookup_binder_pairs bs bs' Γ i z tz w tw :
  NoDup bs.*1 → length bs = length bs' → bs !! i = Some (z, tz) → bs' !! i = Some (w, tw) →
  ren_lookup (binder_pairs bs bs' ++ Γ) (NVar z) = NVar w.
Proof.
  revert bs' Γ i. induction bs as [|[x1 t1] bs IH]; intros [|[x2 t2] bs'] Γ i Hnd Hl Hi Hi'; try done.
  simpl in *. apply NoDup_cons in Hnd as [Hx Hnd]. rewrite <-app_assoc.
  destruct i as [|i]; simpl in Hi, Hi'.
  - injection Hi as <- <-. injection Hi' as <- <-. rewrite ren_lookup_app_notin.
    + cbn [app ren_lookup]. rewrite decide_False by done. by rewrite decide_True.
    + apply binder_pairs_keys_var; [lia|done].
  - eapply IH; [done|lia|done|done].
Qed.

(** ** The tree map *)

Record VSt := MkVSt { vs_ren : Ren; vs_env : TEnv; vs_sup : list Name }.

Definition vsubj (Γr : Ren) (e : Expr) (sup : list Name) : Expr :=
  match fr Γr e sup with Some (e', _) => e' | None => e end.
Definition vsubj_pat (Γr : Ren) (p : Pat) (sup : list Name) : Pat :=
  match fr_pat Γr p sup with Some (p', _) => p' | None => p end.

Definition vjudg (st : VSt) (J : Judg) : Judg :=
  match J with
  | JExp (MkEJ Θ G Ω e t Ω') =>
      JExp (MkEJ Θ (MkTyCtx (vs_env st) (tc_S G) (tc_C G)) Ω (vsubj (vs_ren st) e (vs_sup st)) t Ω')
  | JPat (MkPJ Θ s G Ω p t Ω') =>
      JPat (MkPJ Θ s (MkTyCtx (vs_env st) (tc_S G) (tc_C G)) Ω (vsubj_pat (vs_ren st) p (vs_sup st)) t Ω')
  | _ => J
  end.

Definition vlab (st : VSt) (lab : TLabel) : TLabel := MkTLabel (lrule lab) (vjudg st (lconcl lab)).

Definition nbp (p : Pat) : nat := length (pat_binders_names p).

(** The supply slice of clause [i]. *)
Definition csup (pats : list Pat) (i : nat) (sup : list Name) : list Name :=
  drop (sum_list_with nbp (firstn i pats)) sup.

Definition vchild (st : VSt) (lab : TLabel) (i : nat) : VSt :=
  let '(MkVSt Γr Gn sup) := st in
  match lconcl lab with
  | JExp j =>
      match ej_e j with
      | ELet x t1 e1 e2 =>
          match sup with
          | nx :: sup1 =>
              if decide (i = 0) then MkVSt Γr Gn sup1
              else MkVSt ((NVar x, nx) :: Γr) (<[as_var nx x := t1]> Gn) (drop (length (expr_binders e1)) sup1)
          | [] => st
          end
      | ELetLoc l _ _ => match sup with na :: sup1 => MkVSt ((NAtom (loc_atom l), na) :: Γr) Gn sup1 | [] => st end
      | ELetRegion R _ _ => match sup with nr :: sup1 => MkVSt ((NRegion R, nr) :: Γr) Gn sup1 | [] => st end
      | ECase _ pats => match i with 0 => st | S i' => MkVSt Γr Gn (csup pats i' sup) end
      | _ => st
      end
  | JPat j =>
      match pj_pat j with
      | PClause _ bs _ =>
          match fr_binders Γr bs sup with
          | Some (bs', P, sup1) => MkVSt (P ++ Γr) (bind_vars Gn bs') sup1
          | None => st
          end
      end
  | _ => st
  end.

(** [imap] from index [i], with the function a uniform parameter (so
    that [vt] recurses through it). *)
Fixpoint gomap {A B} (F : nat → A → B) (i : nat) (l : list A) : list B :=
  match l with [] => [] | x :: l' => F i x :: gomap F (S i) l' end.

Lemma gomap_imap {A B} (F : nat → A → B) n l : gomap F n l = imap (λ i x, F (n + i) x) l.
Proof.
  revert n. induction l as [|x l IH]; intros n; simpl; [done|]. rewrite Nat.add_0_r. f_equal.
  rewrite IH. apply imap_ext. intros i y _. by replace (S n + i) with (n + S i) by lia.
Qed.

Fixpoint vt (st : VSt) (t : rtree TLabel) : rtree TLabel :=
  match t with RNode lab ks => RNode (vlab st lab) (gomap (λ i k, vt (vchild st lab i) k) 0 ks) end.

Lemma vt_node st lab ks : vt st (RNode lab ks) = RNode (vlab st lab) (imap (λ i k, vt (vchild st lab i) k) ks).
Proof. simpl. by rewrite gomap_imap. Qed.

Lemma lookup_vt_children st lab ks i k :
  ks !! i = Some k → imap (λ i k, vt (vchild st lab i) k) ks !! i = Some (vt (vchild st lab i) k).
Proof. intros H. by rewrite list_lookup_imap, H. Qed.

Lemma tconcl_vt st t : tconcl (vt st t) = vjudg st (tconcl t).
Proof. by destruct t. Qed.

Lemma rlabel_vt st t : rlabel (vt st t) = vlab st (rlabel t).
Proof. by destruct t. Qed.

(** ** Freshen, construct by construct *)

Fixpoint fr_pats (Γ : Ren) (ps : list Pat) (s : list Name) : option (list Pat * list Name) :=
  match ps with
  | [] => Some ([], s)
  | p :: ps' => '(p', s1) ← fr_pat Γ p s; '(ps'', s2) ← fr_pats Γ ps' s1; Some (p' :: ps'', s2)
  end.

Lemma fr_case Γ v pats sup :
  fr Γ (ECase v pats) sup = '(pats', sup') ← fr_pats Γ pats sup; Some (ECase (ren_val Γ v) pats', sup').
Proof.
  simpl. f_equal. revert sup. induction pats as [|p ps IH]; intros sup; simpl; [done|].
  destruct (fr_pat Γ p sup) as [[p' s1]|]; simpl; [|done]. by rewrite IH.
Qed.

Lemma fr_let_inv Γ x t1 e1 e2 sup e' s' :
  fr Γ (ELet x t1 e1 e2) sup = Some (e', s') →
  ∃ nx sup1 e1' sup2 e2', sup = nx :: sup1 ∧ sort_of nx = 2 ∧ fr Γ e1 sup1 = Some (e1', sup2) ∧
    fr ((NVar x, nx) :: Γ) e2 sup2 = Some (e2', s') ∧ e' = ELet (as_var nx x) (ren_lty Γ t1) e1' e2'.
Proof.
  simpl. destruct (take (NVar x) sup) as [[nx sup1]|] eqn:E1; [|done]. simpl.
  destruct (fr Γ e1 sup1) as [[e1' sup2]|] eqn:E2; [|done]. simpl.
  destruct (fr _ e2 sup2) as [[e2' sup3]|] eqn:E3; [|done]. simpl. intros [= <- <-].
  apply take_Some in E1 as [-> Hs]. by exists nx, sup1, e1', sup2, e2'.
Qed.

Lemma fr_letloc_inv Γ l le e0 sup e' s' :
  fr Γ (ELetLoc l le e0) sup = Some (e', s') →
  ∃ na sup1 e0', sup = na :: sup1 ∧ sort_of na = 0 ∧ fr ((NAtom (loc_atom l), na) :: Γ) e0 sup1 = Some (e0', s') ∧
    e' = ELetLoc (MkLoc (as_atom na (loc_atom l)) (ren_pos Γ (loc_pos l))) (ren_le Γ le) e0'.
Proof.
  simpl. destruct (take _ sup) as [[na sup1]|] eqn:E1; [|done]. simpl.
  destruct (fr _ e0 sup1) as [[e0' sup2]|] eqn:E2; [|done]. simpl. intros [= <- <-].
  apply take_Some in E1 as [-> Hs]. by exists na, sup1, e0'.
Qed.

Lemma fr_letregion_inv Γ R τ e0 sup e' s' :
  fr Γ (ELetRegion R τ e0) sup = Some (e', s') →
  ∃ nr sup1 e0', sup = nr :: sup1 ∧ sort_of nr = 1 ∧ fr ((NRegion R, nr) :: Γ) e0 sup1 = Some (e0', s') ∧
    e' = ELetRegion (as_region nr R) τ e0'.
Proof.
  simpl. destruct (take _ sup) as [[nr sup1]|] eqn:E1; [|done]. simpl.
  destruct (fr _ e0 sup1) as [[e0' sup2]|] eqn:E2; [|done]. simpl. intros [= <- <-].
  apply take_Some in E1 as [-> Hs]. by exists nr, sup1, e0'.
Qed.

Lemma fr_case_inv Γ v pats sup e' s' :
  fr Γ (ECase v pats) sup = Some (e', s') → ∃ ps', fr_pats Γ pats sup = Some (ps', s') ∧ e' = ECase (ren_val Γ v) ps'.
Proof.
  rewrite fr_case. destruct (fr_pats Γ pats sup) as [[ps' s1]|]; simpl; [|done]. intros [= <- <-]. by exists ps'.
Qed.

Lemma fr_pat_inv Γ K bs e0 sup p' s' :
  fr_pat Γ (PClause K bs e0) sup = Some (p', s') →
  ∃ bs' P sup1 e0', fr_binders Γ bs sup = Some (bs', P, sup1) ∧ fr (P ++ Γ) e0 sup1 = Some (e0', s') ∧
    p' = PClause K bs' e0'.
Proof.
  simpl. destruct (fr_binders Γ bs sup) as [[[bs' P] sup1]|]; simpl; [|done].
  destruct (fr _ e0 sup1) as [[e0' sup2]|] eqn:E2; [|done]. simpl. intros [= <- <-]. by exists bs', P, sup1, e0'.
Qed.

Lemma sum_nbp_length ps : sum_list_with nbp ps = length (mjoin (List.map pat_binders_names ps)).
Proof. induction ps as [|p ps IH]; simpl; [done|]. rewrite length_app, IH. done. Qed.

Lemma fr_pats_lookup Γ pats sup ps' s' :
  fr_pats Γ pats sup = Some (ps', s') → length ps' = length pats ∧
  ∀ i p, pats !! i = Some p → ∃ p' s1, ps' !! i = Some p' ∧ fr_pat Γ p (csup pats i sup) = Some (p', s1).
Proof.
  revert sup ps'. induction pats as [|p0 ps IH]; intros sup ps' H; simpl in H.
  - injection H as <- <-. split; [done|]. intros i p Hp. done.
  - destruct (fr_pat Γ p0 sup) as [[p0' s1]|] eqn:E0; [|done]. simpl in H.
    destruct (fr_pats Γ ps s1) as [[ps'' s2]|] eqn:E1; [|done]. simpl in H. injection H as <- <-.
    destruct (IH _ _ E1) as [Hl Hi]. split; [simpl; by rewrite Hl|].
    destruct (proj2 fr_spec _ _ _ _ _ E0) as (u & -> & Hu & _).
    intros [|i] p Hp; simpl in Hp.
    + injection Hp as <-. exists p0', s1. by unfold csup.
    + destruct (Hi i p Hp) as (p' & s3 & Hp' & Hf). exists p', s3. split; [done|].
      unfold csup in *. simpl. rewrite <-drop_drop.
      replace (drop (nbp p0) (u ++ s1)) with s1; [done|].
      unfold nbp. rewrite <-(Forall2_length _ _ _ Hu). by rewrite drop_app_length.
Qed.

Lemma fr_pats_con Γ pats sup ps' s' : fr_pats Γ pats sup = Some (ps', s') → pat_con <$> ps' = pat_con <$> pats.
Proof.
  revert sup ps'. induction pats as [|[K bs e0] ps IH]; intros sup ps' H; cbn [fr_pats] in H; [by injection H as <-|].
  destruct (fr_pat Γ (PClause K bs e0) sup) as [[p0' s1]|] eqn:E0; [|done]. simpl in H.
  destruct (fr_pats Γ ps s1) as [[ps'' s2]|] eqn:E1; [|done]. simpl in H. injection H as <- <-.
  destruct (fr_pat_inv _ _ _ _ _ _ _ E0) as (bs' & P & sup1 & e0' & _ & _ & ->). simpl. f_equal. by eapply IH.
Qed.

(** ** Alignment with the identity *)

Notation AlignedId := (Aligned (λ a : Atom, a) (λ R : Region, R)).

Lemma psin_id n : psin (λ a : Atom, a) (λ R : Region, R) n = n.
Proof. by destruct n. Qed.

(** The binders take the supply's leading names, each atom or region
    binder its own. *)
Definition AlId (bs sup : list Name) : Prop :=
  ∃ used rest, sup = used ++ rest ∧ SameSorts used bs ∧ AlignedId bs used.

Lemma AlId_nil sup : AlId [] sup.
Proof. exists [], sup. split_and!; [done|constructor|intros k b s Hb; done]. Qed.

Lemma AlId_cons b bs s sup : AlId (b :: bs) (s :: sup) → sort_of s = sort_of b ∧ (sort_of b ≠ 2 → b = s) ∧ AlId bs sup.
Proof.
  intros (used & rest & Hsup & Hss & Hal). inversion Hss as [|s' ? used' ? Hs Hss']; subst. injection Hsup as <- ->.
  apply Aligned_cons in Hal as [Hb Hal]. split_and!; [done| |by exists used', rest].
  intros Hn. rewrite <-(psin_id b). by apply Hb.
Qed.

Lemma AlId_app bs1 bs2 sup : AlId (bs1 ++ bs2) sup → AlId bs1 sup ∧ AlId bs2 (drop (length bs1) sup).
Proof.
  intros (used & rest & -> & Hss & Hal). apply SameSorts_app_inv in Hss as (u1 & u2 & -> & H1 & H2).
  pose proof (Forall2_length _ _ _ H1) as Hl. apply Aligned_app in Hal as [A1 A2]; [|done]. split.
  - exists u1, (u2 ++ rest). split_and!; [by rewrite app_assoc|done|done].
  - exists u2, rest. rewrite <-Hl, <-app_assoc, drop_app_length. split_and!; done.
Qed.

Lemma AlId_fr Γ e sup : AlId (expr_binders e) sup → ∃ e' rest, fr Γ e sup = Some (e', rest).
Proof. intros (used & rest & -> & Hss & _). destruct (proj1 fr_defined e Γ used rest Hss) as [e' H]. by exists e', rest. Qed.

Lemma AlId_fr_pat Γ p sup : AlId (pat_binders_names p) sup → ∃ p' rest, fr_pat Γ p sup = Some (p', rest).
Proof. intros (used & rest & -> & Hss & _). destruct (proj2 fr_defined p Γ used rest Hss) as [p' H]. by exists p', rest. Qed.

Lemma AlId_Aligned bs sup : AlId bs sup → AlignedId bs sup.
Proof.
  intros (used & rest & -> & Hss & Hal) k b s Hb Hs. apply (Hal k b s Hb).
  rewrite lookup_app_l in Hs; [done|]. rewrite (Forall2_length _ _ _ Hss). by eapply lookup_lt_Some.
Qed.

(** A clause's renamed binders keep their annotations. *)
Lemma fr_binders_snd Γr bs sup bs' P sup' :
  IdAR Γr → AlignedId (bnames bs) sup → fr_binders Γr bs sup = Some (bs', P, sup') → bs'.*2 = bs.*2.
Proof.
  intros HId. revert sup bs' P sup'. induction bs as [|[x t] bs IH]; intros sup bs' P sup' Hal H; simpl in H.
  - by injection H as <- <- <-.
  - destruct (take (NVar x) sup) as [[nx sup1]|] eqn:E1; [|done]. simpl in H.
    destruct (take _ sup1) as [[na sup2]|] eqn:E2; [|done]. simpl in H.
    destruct (fr_binders Γr bs sup2) as [[[bs'' P'] sup3]|] eqn:E3; [|done]. simpl in H.
    injection H as <- <- <-. apply take_Some in E1 as [-> _]. apply take_Some in E2 as [-> _].
    rewrite bnames_cons in Hal. simpl in Hal. apply Aligned_cons in Hal as [_ Hal].
    apply Aligned_cons in Hal as [Ha Hal]. specialize (Ha ltac:(done)). rewrite psin_id in Ha. subst na.
    rewrite !fmap_cons, (IH _ _ _ _ Hal E3). f_equal. destruct t as [ty [a ρ]]. simpl. by rewrite ren_pos_id.
Qed.

Lemma fmap_snd_eq {B} (f : LTy → B) (bs bs' : list (Var * LTy)) :
  bs'.*2 = bs.*2 → (λ b : Var * LTy, f b.2) <$> bs' = (λ b : Var * LTy, f b.2) <$> bs.
Proof. intros H. change (λ b : Var * LTy, f b.2) with (f ∘ (@snd Var LTy)). by rewrite !list_fmap_compose, H. Qed.

Lemma lookup_snd_eq (bs bs' : list (Var * LTy)) i b :
  bs'.*2 = bs.*2 → bs' !! i = Some b → ∃ b0, bs !! i = Some b0 ∧ b0.2 = b.2.
Proof.
  intros H Hb. assert (Hl : bs'.*2 !! i = bs.*2 !! i) by by rewrite H. rewrite !list_lookup_fmap, Hb in Hl.
  destruct (bs !! i) as [b0|]; [|done]. exists b0. by injection Hl as ->.
Qed.

Lemma ren_var_push n m Γ z : sort_of n ≠ 2 → ren_var ((n, m) :: Γ) z = ren_var Γ z.
Proof. intros Hn. unfold ren_var. simpl. rewrite decide_False; [done|]. intros ->. done. Qed.

Lemma FreeIn_case_clause n v pats i p : pats !! i = Some p → FreeInPat n p → FreeIn n (ECase v pats).
Proof.
  intros Hp Hn. simpl. right. revert i Hp. induction pats as [|q ps IH]; intros [|i] Hp; simpl in Hp; try done.
  - injection Hp as ->. by left.
  - right. by apply (IH i).
Qed.

Lemma pat_names_case v pats i p n : pats !! i = Some p → n ∈ pat_names p → n ∈ expr_names (ECase v pats).
Proof.
  intros Hp Hn. simpl. apply elem_of_app. right. apply elem_of_list_join. exists (pat_names p). split; [done|].
  apply elem_of_list_In, in_map_iff. exists p. split; [done|]. apply elem_of_list_In. by eapply elem_of_list_lookup_2.
Qed.

(** ** The invariant *)

Definition VInvE (Γr : Ren) (Gn Γ : TEnv) (Σ : LocSet) (sup ns : list Name) (fv : Name → Prop) (bs : list Name) : Prop :=
  IdAR Γr ∧ (∀ z t, fv (NVar z) → Γ !! z = Some t → Gn !! ren_var Γr z = Some t) ∧
  (∀ z t, Gn !! z = Some t → lty_loc t ∈ Σ) ∧ AlId bs sup ∧ NoDup (Γr.*2 ++ sup) ∧
  (∀ s, s ∈ sup → sort_of s = 2 → s ∉ ns).

Definition VInv (st : VSt) (J : Judg) : Prop :=
  match J with
  | JExp (MkEJ _ G _ e _ _) =>
      VInvE (vs_ren st) (vs_env st) (tc_G G) (tc_S G) (vs_sup st) (expr_names e) (λ n, FreeIn n e) (expr_binders e)
  | JPat (MkPJ _ _ G _ p _ _) =>
      VInvE (vs_ren st) (vs_env st) (tc_G G) (tc_S G) (vs_sup st) (pat_names p) (λ n, FreeInPat n p)
        (pat_binders_names p)
  | _ => False
  end.

Lemma VInvE_sub Γr Gn Γ Σ sup ns fv bs ns' (fv' : Name → Prop) bs' :
  VInvE Γr Gn Γ Σ sup ns fv bs → (∀ n, n ∈ ns' → n ∈ ns) → (∀ n, fv' n → fv n) → AlId bs' sup →
  VInvE Γr Gn Γ Σ sup ns' fv' bs'.
Proof.
  intros (H1 & H2 & H3 & _ & H5 & H6) Hns Hfv Hal. split_and!; try done.
  - intros z t Hz. by apply H2, Hfv.
  - intros s Hs Hs2 Hin. by apply (H6 s Hs Hs2), Hns.
Qed.

(** An identity pair pushed: a letloc or T-LetRegion child. *)
Lemma VInvE_push Γr Gn Γ Σ n sup ns fv bs ns' (fv' : Name → Prop) bs' :
  VInvE Γr Gn Γ Σ (n :: sup) ns fv bs → sort_of n ≠ 2 → (∀ n0, n0 ∈ ns' → n0 ∈ ns) →
  (∀ z, fv' (NVar z) → fv (NVar z)) → AlId bs' sup → VInvE ((n, n) :: Γr) Gn Γ Σ sup ns' fv' bs'.
Proof.
  intros (H1 & H2 & H3 & _ & H5 & H6) Hn Hns Hfv Hal. split_and!.
  - by apply IdAR_cons.
  - intros z t Hz Ht. rewrite ren_var_push by done. apply H2; [by apply Hfv|done].
  - done.
  - done.
  - simpl. by apply NoDup_move.
  - intros s Hs Hs2 Hin. apply (H6 s); [by right|done|by apply Hns].
Qed.

Lemma ExpPrem_v Θ Γ Σ C PA PN PU e t PO c st e' :
  ExpPrem Θ (eq (MkTyCtx Γ Σ C)) PA PN PU e t PO c → vsubj (vs_ren st) e (vs_sup st) = e' →
  ExpPrem Θ (eq (MkTyCtx (vs_env st) Σ C)) PA PN PU e' t PO (vjudg st c).
Proof. intros (G & Ac & Nc & Uc & Oc & -> & <- & HA & HN & HU & HO)%ExpPrem_inv <-. simpl. by split_and!. Qed.

Lemma PatPrem_v Θ s Γ Σ C PA PN PU p t PO c st p' :
  PatPrem Θ s (eq (MkTyCtx Γ Σ C)) PA PN PU p t PO c → vsubj_pat (vs_ren st) p (vs_sup st) = p' →
  PatPrem Θ s (eq (MkTyCtx (vs_env st) Σ C)) PA PN PU p' t PO (vjudg st c).
Proof. intros (G & Ac & Nc & Uc & Oc & -> & <- & HA & HN & HU & HO)%PatPrem_inv <-. simpl. by split_and!. Qed.

Lemma VInv_ExpPrem Θ Γ Σ C PA PN PU e t PO c st :
  ExpPrem Θ (eq (MkTyCtx Γ Σ C)) PA PN PU e t PO c →
  VInvE (vs_ren st) (vs_env st) Γ Σ (vs_sup st) (expr_names e) (λ n, FreeIn n e) (expr_binders e) → VInv st c.
Proof. intros (G & Ac & Nc & Uc & Oc & -> & <- & _)%ExpPrem_inv H. exact H. Qed.

Lemma VInv_PatPrem Θ s Γ Σ C PA PN PU p t PO c st :
  PatPrem Θ s (eq (MkTyCtx Γ Σ C)) PA PN PU p t PO c →
  VInvE (vs_ren st) (vs_env st) Γ Σ (vs_sup st) (pat_names p) (λ n, FreeInPat n p) (pat_binders_names p) → VInv st c.
Proof. intros (G & Ac & Nc & Uc & Oc & -> & <- & _)%PatPrem_inv H. exact H. Qed.

Lemma vsubj_val Γr v sup : vsubj Γr (EVal v) sup = EVal (ren_val Γr v).
Proof. done. Qed.

Lemma NoDup_drop_sup (l sup : list Name) k : NoDup (l ++ sup) → NoDup (l ++ drop k sup).
Proof. intros H. rewrite <-(take_drop k sup) in H. by apply (NoDup_drop_mid _ (firstn k sup)). Qed.

Lemma elem_of_drop_sup (s : Name) k sup : s ∈ drop k sup → s ∈ sup.
Proof. intros H. by apply (subseteq_drop k sup). Qed.

(** A letloc or T-LetRegion node: its binder is its own pick, so Freshen
    keeps the binder and the location expression. *)
Lemma letloc_subj Γr Gn Γ Σ sup l le e ns (fv : Name → Prop) :
  VInvE Γr Gn Γ Σ sup ns fv (expr_binders (ELetLoc l le e)) →
  ∃ sup1 e0' s', sup = NAtom (loc_atom l) :: sup1 ∧ fr Γr (ELetLoc l le e) sup = Some (ELetLoc l le e0', s') ∧
    fr ((NAtom (loc_atom l), NAtom (loc_atom l)) :: Γr) e sup1 = Some (e0', s').
Proof.
  intros HI. pose proof HI as (HId & _ & _ & Hal & _). destruct (AlId_fr Γr _ _ Hal) as (e' & s' & Hfr).
  pose proof Hfr as (na & sup1 & e0' & -> & Hs & Hfr0 & ->)%fr_letloc_inv.
  apply AlId_cons in Hal as (_ & Hna & _). specialize (Hna ltac:(done)). subst na.
  exists sup1, e0', s'. split_and!; [done| |done]. rewrite Hfr. simpl. rewrite ren_pos_id, ren_le_id by done.
  by destruct l.
Qed.

Lemma letregion_subj Γr Gn Γ Σ sup R τ e ns (fv : Name → Prop) :
  VInvE Γr Gn Γ Σ sup ns fv (expr_binders (ELetRegion R τ e)) →
  ∃ sup1 e0' s', sup = NRegion R :: sup1 ∧ fr Γr (ELetRegion R τ e) sup = Some (ELetRegion R τ e0', s') ∧
    fr ((NRegion R, NRegion R) :: Γr) e sup1 = Some (e0', s').
Proof.
  intros HI. pose proof HI as (HId & _ & _ & Hal & _). destruct (AlId_fr Γr _ _ Hal) as (e' & s' & Hfr).
  pose proof Hfr as (nr & sup1 & e0' & -> & Hs & Hfr0 & ->)%fr_letregion_inv.
  apply AlId_cons in Hal as (_ & Hnr & _). specialize (Hnr ltac:(done)). subst nr.
  exists sup1, e0', s'. split_and!; [done|by rewrite Hfr|done].
Qed.

Lemma letloc_child Γr Gn Γ Σ sup1 l le e :
  VInvE Γr Gn Γ Σ (NAtom (loc_atom l) :: sup1) (expr_names (ELetLoc l le e)) (λ n, FreeIn n (ELetLoc l le e))
    (expr_binders (ELetLoc l le e)) →
  VInvE ((NAtom (loc_atom l), NAtom (loc_atom l)) :: Γr) Gn Γ Σ sup1 (expr_names e) (λ n, FreeIn n e) (expr_binders e).
Proof.
  intros HI. pose proof HI as (_ & _ & _ & Hal & _). apply AlId_cons in Hal as (_ & _ & Hal).
  eapply VInvE_push; [exact HI|done| |intros z Hz; simpl; right; right; split; [done|congruence]|done].
  intros n Hn. simpl. set_solver.
Qed.

Lemma letregion_child Γr Gn Γ Σ sup1 R τ e :
  VInvE Γr Gn Γ Σ (NRegion R :: sup1) (expr_names (ELetRegion R τ e)) (λ n, FreeIn n (ELetRegion R τ e))
    (expr_binders (ELetRegion R τ e)) →
  VInvE ((NRegion R, NRegion R) :: Γr) Gn Γ Σ sup1 (expr_names e) (λ n, FreeIn n e) (expr_binders e).
Proof.
  intros HI. pose proof HI as (_ & _ & _ & Hal & _). apply AlId_cons in Hal as (_ & _ & Hal).
  eapply VInvE_push; [exact HI|done| |intros z Hz; simpl; split; [done|congruence]|done].
  intros n Hn. simpl. set_solver.
Qed.

Lemma AlId_clause pats i p sup :
  pats !! i = Some p → AlId (mjoin (List.map pat_binders_names pats)) sup → AlId (pat_binders_names p) (csup pats i sup).
Proof.
  intros Hp Hal. rewrite <-(take_drop_middle pats i p Hp) in Hal.
  assert (Hj : ∀ l1 l2 : list Pat, mjoin (List.map pat_binders_names (l1 ++ l2)) =
                 mjoin (List.map pat_binders_names l1) ++ mjoin (List.map pat_binders_names l2)).
  { intros l1 l2. induction l1 as [|q l1 IH]; simpl; [done|]. by rewrite IH, app_assoc. }
  rewrite Hj in Hal. simpl in Hal. apply AlId_app in Hal as [_ Hal]. apply AlId_app in Hal as [Hal _].
  unfold csup. by rewrite sum_nbp_length.
Qed.

Section valid.
  Context (DD : Decls) (FD : list FunDecl).

  Theorem TValid_vt t : ∀ st, TValid DD FD t → VInv st (tconcl t) → TValid DD FD (vt st t).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros st Hv HI.
    assert (IHk : ∀ k st', k ∈ ks → TValid DD FD k → VInv st' (tconcl k) → TValid DD FD (vt st' k))
      by (rewrite Forall_forall in IH; intros; by apply IH).
    rewrite vt_node. destruct st as [Γr Gn sup].
    destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - (* T-Var *)
      destruct j as [Θ [Γ Σ C] Ω e t Ω']. apply adequacy_Var in Hv as [Hr ->]. apply adequacy_Var. split; [|done].
      destruct e as [[z|l]| | | | | |]; try done. simpl in HI. destruct HI as (HId & H2 & _).
      destruct Hr as (Hz & HS & HT & HΩ). unfold vlab, vjudg, vsubj. simpl. split_and!; try done.
      apply H2; [by left|done].
    - (* T-Concrete-Loc *)
      destruct j as [Θ [Γ Σ C] Ω e t Ω']. apply adequacy_ConcLoc in Hv as [Hr ->]. apply adequacy_ConcLoc.
      split; [|done]. destruct e as [[z|l]| | | | | |]; try done. simpl in HI. destruct HI as (HId & _).
      unfold vlab, vjudg. cbn [lrule lconcl vs_env vs_ren vs_sup tc_S tc_C]. unfold vsubj. cbn [fr ren_val].
      rewrite ren_loc_id by done. exact Hr.
    - (* T-App *)
      destruct Hs as (ts & xs & ef & Θ & [Γ Σ C] & Ω & fn & locs & args & t & Ω' & ->).
      apply adequacy_App in Hv as (Hr & Hlen & Hks). simpl in HI. pose proof HI as (HId & _ & HB & _).
      unfold vlab, vjudg, vsubj. cbn [lrule lconcl vs_env vs_ren vs_sup tc_S tc_C fr]. rewrite ren_locs_id by done.
      apply adequacy_App. split_and!.
      + apply (Rule_App_env DD FD ts xs ef Θ Γ _ Σ C Ω fn locs args); [by rewrite length_fmap|exact Hr].
      + by rewrite length_imap, length_fmap.
      + intros i v k Hvi Hk. rewrite list_lookup_fmap in Hvi. apply fmap_Some in Hvi as (v0 & Hvi & ->).
        rewrite list_lookup_imap in Hk. destruct (ks !! i) as [k0|] eqn:Hk0; [|done]. injection Hk as <-.
        destruct (Hks i v0 k0 Hvi Hk0) as (Hv0 & a & l' & Ha & Hl' & Hp). split.
        * apply IHk; [by eapply elem_of_list_lookup_2|done|]. eapply VInv_ExpPrem; [exact Hp|].
          eapply VInvE_sub; [exact HI| | |apply AlId_nil].
          -- intros n Hn. simpl. apply elem_of_list_further, elem_of_app. right. apply elem_of_mjoin_fmap.
             exists v0. split; [by eapply elem_of_list_lookup_2|done].
          -- intros n Hn. simpl. right. apply elem_of_mjoin_fmap. exists v0. split; [by eapply elem_of_list_lookup_2|done].
        * exists a, l'. split_and!; [done|done|]. rewrite tconcl_vt. by eapply ExpPrem_v.
    - (* T-DataConstructor *)
      destruct Hs as (τs & Ls & Ls' & Θ & [Γ Σ C] & Ω & K & l & args & t & Ω' & ->).
      apply adequacy_Data in Hv as (Hr & Hlen & Hks). simpl in HI. pose proof HI as (HId & _ & HB & _).
      unfold vlab, vjudg, vsubj. cbn [lrule lconcl vs_env vs_ren vs_sup tc_S tc_C fr]. rewrite ren_loc_id by done.
      apply adequacy_Data. split_and!.
      + apply (Rule_Data_env DD τs Ls Ls' Θ Γ _ Σ C Ω K l args); [by rewrite length_fmap|exact Hr].
      + by rewrite length_imap, length_fmap.
      + intros i v k Hvi Hk. rewrite list_lookup_fmap in Hvi. apply fmap_Some in Hvi as (v0 & Hvi & ->).
        rewrite list_lookup_imap in Hk. destruct (ks !! i) as [k0|] eqn:Hk0; [|done]. injection Hk as <-.
        destruct (Hks i v0 k0 Hvi Hk0) as (Hv0 & H1 & H2).
        assert (HIk : VInvE Γr Gn Γ Σ sup (expr_names (EVal v0)) (λ n, FreeIn n (EVal v0)) (expr_binders (EVal v0))).
        { eapply VInvE_sub; [exact HI| | |apply AlId_nil].
          - intros n Hn. simpl. do 2 apply elem_of_list_further. apply elem_of_mjoin_fmap.
            exists v0. split; [by eapply elem_of_list_lookup_2|done].
          - intros n Hn. simpl. right. apply elem_of_mjoin_fmap. exists v0. split; [by eapply elem_of_list_lookup_2|done]. }
        split_and!.
        * apply IHk; [by eapply elem_of_list_lookup_2|done|].
          destruct (decide (i < num_factored τs (lty_ty t))) as [Hi|Hi].
          -- destruct (H1 Hi) as (τj & _ & Hp). by eapply VInv_ExpPrem.
          -- destruct (H2 ltac:(lia)) as (a & _ & Hp). by eapply VInv_ExpPrem.
        * intros Hi. destruct (H1 Hi) as (τj & Hτ & Hp). exists τj. split; [done|]. rewrite tconcl_vt. by eapply ExpPrem_v.
        * intros Hi. destruct (H2 Hi) as (a & Ha & Hp). exists a. split; [done|]. rewrite tconcl_vt. by eapply ExpPrem_v.
    - (* T-Let *)
      destruct Hs as (mid & Θ & Γ & Σ & C & Ω & x & t1 & e1 & e2 & t & Ω' & ->).
      apply adequacy_Let in Hv as (k0 & k1 & -> & Hv0 & Hv1 & H0 & H1). simpl in HI.
      pose proof HI as (HId & HA & HB & Hal & Hnd & Hfs).
      destruct (AlId_fr Γr (ELet x t1 e1 e2) _ Hal) as (e' & s' & Hfr).
      pose proof Hfr as (nx & sup1 & e1' & sup2 & e2' & -> & Hs & E1 & E2 & ->)%fr_let_inv.
      destruct (proj1 fr_spec _ _ _ _ _ E1) as (u & -> & Hu & _).
      apply AlId_cons in Hal as (_ & _ & Hal). apply AlId_app in Hal as [Hal1 Hal2].
      assert (Hd : drop (length (expr_binders e1)) (u ++ sup2) = sup2)
        by (apply drop_app_length'; by rewrite (Forall2_length _ _ _ Hu)).
      rewrite Hd in Hal2.
      unfold vlab, vjudg. cbn [lrule lconcl vs_env vs_ren vs_sup tc_S tc_C]. unfold vsubj at 1. rewrite Hfr.
      rewrite ren_lty_id by done. cbn [imap compose].
      change (vchild _ _ 0) with (MkVSt Γr Gn (u ++ sup2)).
      change (vchild _ _ (S 0)) with (MkVSt ((NVar x, nx) :: Γr) (<[as_var nx x := t1]> Gn) (drop (length (expr_binders e1)) (u ++ sup2))).
      rewrite Hd. apply adequacy_Let.
      exists (vt (MkVSt Γr Gn (u ++ sup2)) k0), (vt (MkVSt ((NVar x, nx) :: Γr) (<[as_var nx x := t1]> Gn) sup2) k1).
      split_and!.
      + done.
      + apply IHk; [by left|done|]. eapply VInv_ExpPrem; [exact H0|]. simpl. split_and!.
        * done.
        * intros z s0 Hz Hs0. apply HA; [by right; left|done].
        * done.
        * done.
        * by apply (NoDup_drop_mid _ [nx]).
        * intros s0 Hs0 Hs2 Hin. apply (Hfs s0); [by right|done|]. simpl. set_solver.
      + apply IHk; [by right; left|done|]. eapply VInv_ExpPrem; [exact H1|]. simpl. split_and!.
        * apply IdAR_cons; [done|done|]. intros Hc. by exfalso.
        * intros z s0 Hz Hs0. destruct (decide (z = x)) as [->|Hne].
          -- rewrite lookup_insert in Hs0. injection Hs0 as <-. unfold ren_var. simpl. rewrite decide_True by done.
             apply lookup_insert.
          -- rewrite lookup_insert_ne in Hs0 by done. unfold ren_var at 1. simpl. rewrite decide_False by congruence.
             fold (ren_var Γr z). rewrite lookup_insert_ne.
             ++ apply HA; [right; right; split; [done|congruence]|done].
             ++ intros Heq. assert (Hnx : NVar (as_var nx x) = nx) by by apply as_var_sort.
                destruct (ren_var_cases Γr z (proj1 HId)) as [Hw|Hw].
                ** rewrite Hw in Heq. apply (Hfs nx); [by left|done|]. rewrite <-Hnx, Heq. simpl.
                   do 3 apply elem_of_list_further. apply elem_of_app. right. by apply (proj1 FreeIn_names).
                ** rewrite <-Heq, Hnx in Hw. apply NoDup_app in Hnd as (_ & Hd' & _). apply (Hd' nx Hw). by left.
        * intros z s0 Hz. destruct (decide (z = as_var nx x)) as [->|Hne].
          -- rewrite lookup_insert in Hz. injection Hz as <-. set_solver.
          -- rewrite lookup_insert_ne in Hz by done. apply elem_of_union_l. by apply (HB z).
        * done.
        * simpl. apply NoDup_move in Hnd. by apply (NoDup_drop_mid (nx :: _) u).
        * intros s0 Hs0 Hs2 Hin. apply (Hfs s0); [right; apply elem_of_app; by right|done|]. simpl. set_solver.
      + rewrite tconcl_vt. eapply ExpPrem_v; [exact H0|]. simpl. unfold vsubj. by rewrite E1.
      + rewrite tconcl_vt. eapply ExpPrem_v; [exact H1|]. simpl. unfold vsubj. by rewrite E2.
    - (* T-Pattern *)
      destruct Hs as (Θ & s & Γ & Σ & C & Ω & K & bs & e & t & Ω' & ->).
      apply adequacy_Pattern in Hv as (Hr & k & -> & Hv0 & Hp). simpl in HI.
      pose proof HI as (HId & HA & HB & Hal & Hnd & Hfs).
      destruct (AlId_fr_pat Γr (PClause K bs e) _ Hal) as (p' & s' & Hfr).
      pose proof Hfr as (bs' & P & sup1 & e0' & E1 & E2 & ->)%fr_pat_inv.
      destruct (fr_binders_spec _ _ _ _ _ _ E1) as (u & -> & Hu & Hb' & Hl & HP & _).
      destruct (AlId_app (bnames bs) (expr_binders e) _ Hal) as [Halb Hale].
      assert (Hd : drop (length (bnames bs)) (u ++ sup1) = sup1)
        by (apply drop_app_length'; by rewrite (Forall2_length _ _ _ Hu)).
      rewrite Hd in Hale.
      assert (Hsnd : bs'.*2 = bs.*2) by (eapply fr_binders_snd; [done|by apply AlId_Aligned|exact E1]).
      assert (Hndu : NoDup u) by (apply NoDup_app in Hnd as (_ & _ & Hnd'); by apply NoDup_app in Hnd' as [? _]).
      assert (Hnd1 : NoDup bs'.*1) by (apply bnames_NoDup_vars; by rewrite Hb').
      destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6).
      unfold vlab, vjudg. cbn [lrule lconcl vs_env vs_ren vs_sup tc_S tc_C]. unfold vsubj_pat at 1. rewrite Hfr.
      cbn [imap compose].
      assert (Hch : vchild (MkVSt Γr Gn (u ++ sup1))
                      (MkTLabel RPattern (JPat (MkPJ Θ s (MkTyCtx Γ Σ C) Ω (PClause K bs e) t Ω'))) 0 =
                    MkVSt (P ++ Γr) (bind_vars Gn bs') sup1) by (simpl; by rewrite E1).
      rewrite Hch. apply adequacy_Pattern. split.
      + assert (Hτ : (λ b : Var * LTy, lty_ty b.2) <$> bs' = (λ b : Var * LTy, lty_ty b.2) <$> bs)
          by exact (fmap_snd_eq lty_ty bs bs' Hsnd).
        assert (Ha : (λ b : Var * LTy, loc_atom (lty_loc b.2)) <$> bs' = (λ b : Var * LTy, loc_atom (lty_loc b.2)) <$> bs)
          by exact (fmap_snd_eq (λ t, loc_atom (lty_loc t)) bs bs' Hsnd).
        simpl. rewrite Hτ, Ha. split_and!.
        * done.
        * intros i b Hbi. destruct (lookup_snd_eq bs bs' i b Hsnd Hbi) as (b0 & Hb0 & Heq). rewrite <-Heq.
          eapply FreshCtx_tenv; [intros ? [=]|exact HB|exact (H2 i b0 Hb0)].
        * done.
        * done.
        * intros i b Hbi. destruct (lookup_snd_eq bs bs' i b Hsnd Hbi) as (b0 & Hb0 & Heq). rewrite <-Heq.
          exact (H5 i b0 Hb0).
        * intros i b Hbi. destruct (lookup_snd_eq bs bs' i b Hsnd Hbi) as (b0 & Hb0 & Heq). rewrite <-Heq.
          exact (H6 i b0 Hb0).
      + assert (Hbl : bind_locs Σ bs' = bind_locs Σ bs)
          by (unfold bind_locs; do 2 f_equal; exact (fmap_snd_eq lty_loc bs bs' Hsnd)).
        eexists. split_and!; [done| |].
        * apply IHk; [by left|done|]. eapply VInv_ExpPrem; [exact Hp|]. simpl. split_and!.
          -- split; [apply Forall_app; split; [rewrite HP; apply binder_pairs_SortOK|apply HId]|].
             intros a b [Hin|Hin]%elem_of_app Ha'.
             ++ pose proof (fr_binders_maps (λ a, a) (λ R, R) _ _ _ _ _ _ E1 (AlId_Aligned _ _ Halb) a b Hin Ha') as Hm.
                by rewrite psin_id in Hm.
             ++ by apply HId.
          -- intros z t0 Hz Ht0. destruct (decide (z ∈ bs.*1)) as [Hin|Hout].
             ++ apply elem_of_list_lookup in Hin as (i & Hi). rewrite list_lookup_fmap in Hi.
                destruct (bs !! i) as [[z' tz]|] eqn:Hbi; [|done]. simpl in Hi. injection Hi as ->.
                destruct (lookup_lt_is_Some_2 bs' i) as [[w tw] Hbi']; [rewrite Hl; by eapply lookup_lt_Some|].
                rewrite (lookup_bind_vars_in Γ bs i z tz H4 Hbi) in Ht0. injection Ht0 as <-.
                assert (Htw : tw = tz).
                { assert (Hq : bs'.*2 !! i = bs.*2 !! i) by by rewrite Hsnd.
                  rewrite !list_lookup_fmap, Hbi, Hbi' in Hq. by injection Hq. }
                subst tw. assert (Hw : ren_var (P ++ Γr) z = w).
                { unfold ren_var. rewrite HP, (ren_lookup_binder_pairs bs bs' Γr i z tz w tz H4 (eq_sym Hl) Hbi Hbi').
                  done. }
                rewrite Hw. exact (lookup_bind_vars_in Gn bs' i w tz Hnd1 Hbi').
             ++ rewrite lookup_bind_vars_notin in Ht0 by done.
                assert (Hw : ren_var (P ++ Γr) z = ren_var Γr z).
                { unfold ren_var. rewrite HP, ren_lookup_app_notin; [done|]. apply binder_pairs_keys_var; [lia|done]. }
                rewrite Hw, lookup_bind_vars_notin.
                ** apply HA; [|done]. right. split; [done|]. intros b Hb. split; [|done].
                   intros [= Hzb]. apply Hout. apply elem_of_list_fmap. by exists b.
                ** intros Hin. apply bnames_vars in Hin. rewrite Hb' in Hin.
                   destruct (ren_var_cases Γr z (proj1 HId)) as [Hc|Hc].
                   --- rewrite Hc in Hin. apply (Hfs (NVar z)); [apply elem_of_app; by left|done|].
                       apply elem_of_app. right. by apply (proj1 FreeIn_names).
                   --- apply NoDup_app in Hnd as (_ & Hd' & _). apply (Hd' _ Hc). apply elem_of_app. by left.
          -- intros z t0 Hz. apply bind_vars_entries in Hz as [Hz|(b & Hb & <-)].
             ++ unfold bind_locs. apply elem_of_union_l. by apply (HB z).
             ++ rewrite <-Hbl. unfold bind_locs. apply elem_of_union_r. apply elem_of_list_to_set.
                apply elem_of_list_fmap. by exists b.
          -- done.
          -- rewrite fmap_app, HP, binder_pairs_rights, Hb' by lia.
             assert (Hp' : (u ++ Γr.*2) ++ sup1 ≡ₚ Γr.*2 ++ u ++ sup1) by solve_Permutation. by rewrite Hp'.
          -- intros s0 Hs0 Hs2 Hin. apply (Hfs s0); [apply elem_of_app; by right|done|]. apply elem_of_app. by right.
        * rewrite tconcl_vt, Hbl. eapply ExpPrem_v; [exact Hp|]. simpl. unfold vsubj. by rewrite E2.
    - (* T-Case *)
      destruct Hs as (s & Θ & [Γ Σ C] & Ω & v & pats & t & Ω' & ->).
      apply adequacy_Case in Hv as (Hr & Hlen & (k0 & Hk0 & Hv0 & H0) & Hks). simpl in HI.
      pose proof HI as (HId & HA & HB & Hal & Hnd & Hfs).
      destruct (AlId_fr Γr (ECase v pats) _ Hal) as (e' & s' & Hfr).
      pose proof Hfr as (ps' & Eps & ->)%fr_case_inv.
      destruct (fr_pats_lookup _ _ _ _ _ Eps) as [Hlp Hlk].
      unfold vlab, vjudg. cbn [lrule lconcl vs_env vs_ren vs_sup tc_S tc_C]. unfold vsubj at 1. rewrite Hfr.
      apply adequacy_Case. split_and!.
      + unfold Rule_Case in *. cbn [ej_e] in *. destruct Hr as [Hr1 Hr2]. rewrite (fr_pats_con _ _ _ _ _ Eps). done.
      + by rewrite length_imap, Hlen, Hlp.
      + exists (vt (MkVSt Γr Gn sup) k0). split_and!.
        * by rewrite list_lookup_imap, Hk0.
        * apply IHk; [by eapply elem_of_list_lookup_2|done|]. eapply VInv_ExpPrem; [exact H0|].
          eapply VInvE_sub; [exact HI| | |apply AlId_nil]; intros n Hn; simpl; [apply elem_of_app; by left|by left].
        * rewrite tconcl_vt. eapply ExpPrem_v; [exact H0|]. done.
      + intros i p k Hp Hk. rewrite list_lookup_imap in Hk. destruct (ks !! S i) as [k1|] eqn:Hk1; [|done].
        injection Hk as <-.
        destruct (lookup_lt_is_Some_2 pats i) as [p0 Hp0]; [rewrite <-Hlp; by eapply lookup_lt_Some|].
        destruct (Hlk i p0 Hp0) as (p0' & s1 & Hp0' & Hf0). rewrite Hp in Hp0'. injection Hp0' as <-.
        destruct (Hks i p0 k1 Hp0 Hk1) as (Hv1 & H1).
        change (vchild _ _ (S i)) with (MkVSt Γr Gn (csup pats i sup)). split.
        * apply IHk; [by eapply elem_of_list_lookup_2|done|]. eapply VInv_PatPrem; [exact H1|]. simpl. split_and!.
          -- done.
          -- intros z t0 Hz Ht0. apply HA; [|done]. exact (FreeIn_case_clause (NVar z) v pats i p0 Hp0 Hz).
          -- done.
          -- by apply AlId_clause.
          -- unfold csup. by apply NoDup_drop_sup.
          -- intros s0 Hs0 Hs2 Hin. apply (Hfs s0); [by eapply elem_of_drop_sup|done|].
             exact (pat_names_case v pats i p0 s0 Hp0 Hin).
        * rewrite tconcl_vt. eapply PatPrem_v; [exact H1|]. simpl. unfold vsubj_pat. by rewrite Hf0.
    - (* T-LetLoc-Start *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & R & τ & e & t & Ω' & ->).
      apply adequacy_Start in Hv as (Hr & k & -> & Hv0 & Hp). simpl in HI.
      destruct (letloc_subj Γr Gn Γ Σ sup l (LStart R τ) e _ _ HI) as (sup1 & e0' & s' & -> & Hfr & Hfr0).
      unfold vlab, vjudg. cbn [lrule lconcl vs_env vs_ren vs_sup tc_S tc_C]. unfold vsubj at 1. rewrite Hfr. cbn [imap compose].
      change (vchild _ _ 0) with (MkVSt ((NAtom (loc_atom l), NAtom (loc_atom l)) :: Γr) Gn sup1).
      apply adequacy_Start. split; [eapply Rule_Start_env; [exact (proj1 (proj2 (proj2 HI)))|exact Hr]|].
      eexists. split_and!; [done| |].
      + apply IHk; [by left|done|]. eapply VInv_ExpPrem; [exact Hp|]. exact (letloc_child Γr Gn Γ Σ sup1 l (LStart R τ) e HI).
      + rewrite tconcl_vt. eapply ExpPrem_v; [exact Hp|]. simpl. unfold vsubj. by rewrite Hfr0.
    - (* T-LetLoc-Advance-Tags *)
      destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l & l' & K & e & t & Ω' & ->).
      apply adequacy_Tags in Hv as (Hr & k & -> & Hv0 & Hp). simpl in HI.
      destruct (letloc_subj Γr Gn Γ Σ sup l (LAdvTags l' K) e _ _ HI) as (sup1 & e0' & s' & -> & Hfr & Hfr0).
      unfold vlab, vjudg. cbn [lrule lconcl vs_env vs_ren vs_sup tc_S tc_C]. unfold vsubj at 1. rewrite Hfr. cbn [imap compose].
      change (vchild _ _ 0) with (MkVSt ((NAtom (loc_atom l), NAtom (loc_atom l)) :: Γr) Gn sup1).
      apply adequacy_Tags. split; [eapply Rule_Tags_env; [exact (proj1 (proj2 (proj2 HI)))|exact Hr]|].
      eexists. split_and!; [done| |].
      + apply IHk; [by left|done|]. eapply VInv_ExpPrem; [exact Hp|]. exact (letloc_child Γr Gn Γ Σ sup1 l (LAdvTags l' K) e HI).
      + rewrite tconcl_vt. eapply ExpPrem_v; [exact Hp|]. simpl. unfold vsubj. by rewrite Hfr0.
    - (* T-LetLoc-Advance-Field *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & l' & K & jj & t0 & e & t & Ω' & ->).
      apply adequacy_Field in Hv as (Hr & k & -> & Hv0 & Hp). simpl in HI.
      destruct (letloc_subj Γr Gn Γ Σ sup l (LAdvField l' K jj t0) e _ _ HI) as (sup1 & e0' & s' & -> & Hfr & Hfr0).
      unfold vlab, vjudg. cbn [lrule lconcl vs_env vs_ren vs_sup tc_S tc_C]. unfold vsubj at 1. rewrite Hfr. cbn [imap compose].
      change (vchild _ _ 0) with (MkVSt ((NAtom (loc_atom l), NAtom (loc_atom l)) :: Γr) Gn sup1).
      apply adequacy_Field. split; [eapply Rule_Field_env; [exact (proj1 (proj2 (proj2 HI)))|exact Hr]|].
      eexists. split_and!; [done| |].
      + apply IHk; [by left|done|]. eapply VInv_ExpPrem; [exact Hp|]. exact (letloc_child Γr Gn Γ Σ sup1 l (LAdvField l' K jj t0) e HI).
      + rewrite tconcl_vt. eapply ExpPrem_v; [exact Hp|]. simpl. unfold vsubj. by rewrite Hfr0.
    - (* T-LetLoc-After *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & t' & e & t & Ω' & ->).
      apply adequacy_After in Hv as (Hr & k & -> & Hv0 & Hp). simpl in HI.
      destruct (letloc_subj Γr Gn Γ Σ sup l (LAfter t') e _ _ HI) as (sup1 & e0' & s' & -> & Hfr & Hfr0).
      unfold vlab, vjudg. cbn [lrule lconcl vs_env vs_ren vs_sup tc_S tc_C]. unfold vsubj at 1. rewrite Hfr. cbn [imap compose].
      change (vchild _ _ 0) with (MkVSt ((NAtom (loc_atom l), NAtom (loc_atom l)) :: Γr) Gn sup1).
      apply adequacy_After. split; [eapply Rule_After_env; [exact (proj1 (proj2 (proj2 HI)))|exact Hr]|].
      eexists. split_and!; [done| |].
      + apply IHk; [by left|done|]. eapply VInv_ExpPrem; [exact Hp|]. exact (letloc_child Γr Gn Γ Σ sup1 l (LAfter t') e HI).
      + rewrite tconcl_vt. eapply ExpPrem_v; [exact Hp|]. simpl. unfold vsubj. by rewrite Hfr0.
    - (* T-LetRegion *)
      destruct Hs as (A2 & U2 & Θ & [Γ Σ C] & A & N & U & R & τa & e & t & Ω' & ->).
      apply adequacy_LetRegion in Hv as (Hr & k & -> & Hv0 & Hp). simpl in HI.
      destruct (letregion_subj Γr Gn Γ Σ sup R τa e _ _ HI) as (sup1 & e0' & s' & -> & Hfr & Hfr0).
      unfold vlab, vjudg. cbn [lrule lconcl vs_env vs_ren vs_sup tc_S tc_C]. unfold vsubj at 1. rewrite Hfr. cbn [imap compose].
      change (vchild _ _ 0) with (MkVSt ((NRegion R, NRegion R) :: Γr) Gn sup1).
      apply adequacy_LetRegion. split; [eapply Rule_LetRegion_env; [exact (proj1 (proj2 (proj2 HI)))|exact Hr]|].
      eexists. split_and!; [done| |].
      + apply IHk; [by left|done|]. eapply VInv_ExpPrem; [exact Hp|]. exact (letregion_child Γr Gn Γ Σ sup1 R τa e HI).
      + rewrite tconcl_vt. eapply ExpPrem_v; [exact Hp|]. simpl. unfold vsubj. by rewrite Hfr0.
    - (* T-FunctionDef *)
      destruct Hs as (Nb & Θ & fd & ->). done.
    - (* T-Program *)
      destruct Hs as (R & L & Θ & P & t & Ω' & ->). done.
  Qed.
End valid.

(** ** Shape *)

Lemma subtree_at_vt t st p :
  (subtree_at t p = None ↔ subtree_at (vt st t) p = None) ∧
  ∀ u, subtree_at t p = Some u → ∃ st', subtree_at (vt st t) p = Some (vt st' u).
Proof.
  revert t st. induction p as [|i p IH]; intros [lab ks] st.
  - split; [done|]. intros u [= <-]. by exists st.
  - rewrite vt_node. simpl. rewrite list_lookup_imap. destruct (ks !! i) as [k|]; simpl; [apply IH|].
    split; [done|]. by intros u.
Qed.

Lemma label_at_vt t st p lab : label_at t p = Some lab → ∃ st', label_at (vt st t) p = Some (vlab st' lab).
Proof.
  unfold label_at. intros Hl. destruct (subtree_at t p) as [[lab' ks]|] eqn:E; simpl in Hl; [|done].
  injection Hl as <-. destruct (proj2 (subtree_at_vt t st p) _ E) as [st' ->]. exists st'. by rewrite vt_node.
Qed.

Lemma label_at_vt_inv t st p lab' :
  label_at (vt st t) p = Some lab' → ∃ st' lab, label_at t p = Some lab ∧ lab' = vlab st' lab.
Proof.
  unfold label_at. intros Hl. destruct (subtree_at t p) as [u|] eqn:E.
  - destruct (proj2 (subtree_at_vt t st p) _ E) as [st' Hs]. rewrite Hs in Hl. destruct u as [lab ks].
    rewrite vt_node in Hl. simpl in Hl. injection Hl as <-. exists st', lab. by split.
  - apply (subtree_at_vt t st p) in E. by rewrite E in Hl.
Qed.

Lemma IsNode_vt t st p : IsNode (vt st t) p ↔ IsNode t p.
Proof.
  unfold IsNode. destruct (subtree_at t p) as [u|] eqn:E.
  - destruct (proj2 (subtree_at_vt t st p) _ E) as [st' ->]. split; by eexists.
  - apply (subtree_at_vt t st p) in E. rewrite E. split; by intros [].
Qed.

Lemma child_role_vt st lab i : child_role (vlab st lab) i = child_role lab i.
Proof. destruct lab as [r J]. unfold child_role, vlab. simpl. destruct r; try done. by destruct J as [[]|[]| |]. Qed.

Lemma role_at_vt t st p : role_at (vt st t) p = role_at t p.
Proof.
  unfold role_at. destruct p as [|i p]; [done|]. destruct (last (i :: p)) as [j|]; [|done].
  match goal with |- context [label_at t ?q] => destruct (label_at t q) as [lab|] eqn:E end.
  - destruct (label_at_vt t st _ lab E) as [st' ->]. simpl. by rewrite child_role_vt.
  - match goal with |- context [label_at (vt st t) ?q] => destruct (label_at (vt st t) q) as [lab'|] eqn:E' end; [|done].
    destruct (label_at_vt_inv t st _ lab' E') as (st' & lab & Hl & _). congruence.
Qed.

(** Freshen keeps each subject's construct, and a case's clause count. *)
Lemma vsubj_case Γr v pats sup : ∃ v' ps', vsubj Γr (ECase v pats) sup = ECase v' ps' ∧ length ps' = length pats.
Proof.
  unfold vsubj. destruct (fr Γr (ECase v pats) sup) as [[e' s']|] eqn:E; [|by exists v, pats].
  destruct (fr_case_inv _ _ _ _ _ _ E) as (ps' & Eps & ->). exists (ren_val Γr v), ps'. split; [done|].
  by destruct (fr_pats_lookup _ _ _ _ _ Eps) as [? _].
Qed.

Lemma vsubj_not_case Γr e sup : (∀ v pats, e ≠ ECase v pats) → ∀ v pats, vsubj Γr e sup ≠ ECase v pats.
Proof.
  intros He v pats. unfold vsubj. destruct (fr Γr e sup) as [[e' s']|] eqn:E; [|apply He].
  destruct e as [w|f locs args|K l args|x t1 e1 e2|l le e0|R τ e0|w ps]; try (by edestruct He).
  - simpl in E. by injection E as <-.
  - simpl in E. by injection E as <-.
  - simpl in E. by injection E as <-.
  - by destruct (fr_let_inv _ _ _ _ _ _ _ _ E) as (? & ? & ? & ? & ? & _ & _ & _ & _ & ->).
  - by destruct (fr_letloc_inv _ _ _ _ _ _ _ E) as (? & ? & ? & _ & _ & _ & ->).
  - by destruct (fr_letregion_inv _ _ _ _ _ _ _ E) as (? & ? & ? & _ & _ & _ & ->).
Qed.

Lemma vsubj_clauses Γr e sup :
  match vsubj Γr e sup with ECase _ ps => Some (length ps) | _ => None end =
  match e with ECase _ ps => Some (length ps) | _ => None end.
Proof.
  destruct e as [w|f locs args|K l args|x t1 e1 e2|l le e0|R τ e0|v pats].
  7: { destruct (vsubj_case Γr v pats sup) as (v' & ps' & -> & Hl). by rewrite Hl. }
  all: match goal with |- context [vsubj ?G ?e ?s] =>
         pose proof (vsubj_not_case G e s ltac:(by intros ? ? ?)) as Hv; destruct (vsubj G e s); try done; by edestruct Hv
       end.
Qed.

Lemma case_clauses_vt st lab : case_clauses (vlab st lab) = case_clauses lab.
Proof.
  destruct lab as [r J]. unfold case_clauses, vlab. simpl.
  destruct r; destruct J as [[Θ G Ω e t Ω']|[]| |]; simpl; try done; apply vsubj_clauses.
Qed.

Lemma ClauseComplete_vt t st : ClauseComplete (vt st t) ↔ ClauseComplete t.
Proof.
  unfold ClauseComplete. split.
  - intros H p lab n Hl Hn. destruct (label_at_vt t st p lab Hl) as [st' Hl']. apply (H p _ n Hl').
    by rewrite case_clauses_vt.
  - intros H p lab' n Hl Hn. destruct (label_at_vt_inv t st p lab' Hl) as (st' & lab & Hl0 & ->).
    rewrite case_clauses_vt in Hn. by apply (H p lab n).
Qed.

(** ** The invariant at every node *)

Section nodes.
  Context (DD : Decls) (FD : list FunDecl).

  (** The invariant passes from a node to each child, at the child's
      state. *)
  Lemma vt_child_inv lab ks st :
    TValid DD FD (RNode lab ks) → VInv st (lconcl lab) →
    ∀ i k, ks !! i = Some k → VInv (vchild st lab i) (tconcl k).
  Proof.
    intros Hv HI. destruct st as [Γr Gn sup].
    destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - apply adequacy_Var in Hv as [_ ->]. by intros i k ?.
    - apply adequacy_ConcLoc in Hv as [_ ->]. by intros i k ?.
    - destruct Hs as (ts & xs & ef & Θ & [Γ Σ C] & Ω & fn & locs & args & t & Ω' & ->).
      apply adequacy_App in Hv as (Hr & Hlen & Hks). simpl in HI. intros i k Hk.
      destruct (lookup_lt_is_Some_2 args i) as [v0 Hvi]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
      destruct (Hks i v0 k Hvi Hk) as (_ & a & l' & _ & _ & Hp). eapply VInv_ExpPrem; [exact Hp|].
      eapply VInvE_sub; [exact HI| | |apply AlId_nil].
      + intros n Hn. simpl. apply elem_of_list_further, elem_of_app. right. apply elem_of_mjoin_fmap.
        exists v0. split; [by eapply elem_of_list_lookup_2|done].
      + intros n Hn. simpl. right. apply elem_of_mjoin_fmap. exists v0. split; [by eapply elem_of_list_lookup_2|done].
    - destruct Hs as (τs & Ls & Ls' & Θ & [Γ Σ C] & Ω & K & l & args & t & Ω' & ->).
      apply adequacy_Data in Hv as (Hr & Hlen & Hks). simpl in HI. intros i k Hk.
      destruct (lookup_lt_is_Some_2 args i) as [v0 Hvi]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
      destruct (Hks i v0 k Hvi Hk) as (_ & H1 & H2).
      assert (HIk : VInvE Γr Gn Γ Σ sup (expr_names (EVal v0)) (λ n, FreeIn n (EVal v0)) (expr_binders (EVal v0))).
      { eapply VInvE_sub; [exact HI| | |apply AlId_nil].
        - intros n Hn. simpl. do 2 apply elem_of_list_further. apply elem_of_mjoin_fmap.
          exists v0. split; [by eapply elem_of_list_lookup_2|done].
        - intros n Hn. simpl. right. apply elem_of_mjoin_fmap. exists v0. split; [by eapply elem_of_list_lookup_2|done]. }
      destruct (decide (i < num_factored τs (lty_ty t))) as [Hi|Hi].
      + destruct (H1 Hi) as (τj & _ & Hp). by eapply VInv_ExpPrem.
      + destruct (H2 ltac:(lia)) as (a & _ & Hp). by eapply VInv_ExpPrem.
    - destruct Hs as (mid & Θ & Γ & Σ & C & Ω & x & t1 & e1 & e2 & t & Ω' & ->).
      apply adequacy_Let in Hv as (k0 & k1 & -> & Hv0 & Hv1 & H0 & H1). simpl in HI.
      pose proof HI as (HId & HA & HB & Hal & Hnd & Hfs).
      destruct (AlId_fr Γr (ELet x t1 e1 e2) _ Hal) as (e' & s' & Hfr).
      pose proof Hfr as (nx & sup1 & e1' & sup2 & e2' & -> & Hs & E1 & E2 & ->)%fr_let_inv.
      destruct (proj1 fr_spec _ _ _ _ _ E1) as (u & -> & Hu & _).
      apply AlId_cons in Hal as (_ & _ & Hal). apply AlId_app in Hal as [Hal1 Hal2].
      assert (Hd : drop (length (expr_binders e1)) (u ++ sup2) = sup2)
        by (apply drop_app_length'; by rewrite (Forall2_length _ _ _ Hu)).
      rewrite Hd in Hal2. intros [|[|i]] k Hk; simpl in Hk; try done; injection Hk as <-.
      + change (vchild _ _ 0) with (MkVSt Γr Gn (u ++ sup2)).
        eapply VInv_ExpPrem; [exact H0|]. simpl. split_and!.
        * done.
        * intros z s0 Hz Hs0. apply HA; [by right; left|done].
        * done.
        * done.
        * by apply (NoDup_drop_mid _ [nx]).
        * intros s0 Hs0 Hs2 Hin. apply (Hfs s0); [by right|done|]. simpl. set_solver.
      + change (vchild _ _ 1) with
          (MkVSt ((NVar x, nx) :: Γr) (<[as_var nx x := t1]> Gn) (drop (length (expr_binders e1)) (u ++ sup2))).
        rewrite Hd. eapply VInv_ExpPrem; [exact H1|]. simpl. split_and!.
        * apply IdAR_cons; [done|done|]. intros Hc. by exfalso.
        * intros z s0 Hz Hs0. destruct (decide (z = x)) as [->|Hne].
          -- rewrite lookup_insert in Hs0. injection Hs0 as <-. unfold ren_var. simpl. rewrite decide_True by done.
             apply lookup_insert.
          -- rewrite lookup_insert_ne in Hs0 by done. unfold ren_var at 1. simpl. rewrite decide_False by congruence.
             fold (ren_var Γr z). rewrite lookup_insert_ne.
             ++ apply HA; [right; right; split; [done|congruence]|done].
             ++ intros Heq. assert (Hnx : NVar (as_var nx x) = nx) by by apply as_var_sort.
                destruct (ren_var_cases Γr z (proj1 HId)) as [Hw|Hw].
                ** rewrite Hw in Heq. apply (Hfs nx); [by left|done|]. rewrite <-Hnx, Heq. simpl.
                   do 3 apply elem_of_list_further. apply elem_of_app. right. by apply (proj1 FreeIn_names).
                ** rewrite <-Heq, Hnx in Hw. apply NoDup_app in Hnd as (_ & Hd' & _). apply (Hd' nx Hw). by left.
        * intros z s0 Hz. destruct (decide (z = as_var nx x)) as [->|Hne].
          -- rewrite lookup_insert in Hz. injection Hz as <-. set_solver.
          -- rewrite lookup_insert_ne in Hz by done. apply elem_of_union_l. by apply (HB z).
        * done.
        * simpl. apply NoDup_move in Hnd. by apply (NoDup_drop_mid (nx :: _) u).
        * intros s0 Hs0 Hs2 Hin. apply (Hfs s0); [right; apply elem_of_app; by right|done|]. simpl. set_solver.
    - destruct Hs as (Θ & s & Γ & Σ & C & Ω & K & bs & e & t & Ω' & ->).
      apply adequacy_Pattern in Hv as (Hr & k0 & -> & Hv0 & Hp). simpl in HI.
      pose proof HI as (HId & HA & HB & Hal & Hnd & Hfs).
      destruct (AlId_fr_pat Γr (PClause K bs e) _ Hal) as (p' & s' & Hfr).
      pose proof Hfr as (bs' & P & sup1 & e0' & E1 & E2 & ->)%fr_pat_inv.
      destruct (fr_binders_spec _ _ _ _ _ _ E1) as (u & -> & Hu & Hb' & Hl & HP & _).
      destruct (AlId_app (bnames bs) (expr_binders e) _ Hal) as [Halb Hale].
      assert (Hd : drop (length (bnames bs)) (u ++ sup1) = sup1)
        by (apply drop_app_length'; by rewrite (Forall2_length _ _ _ Hu)).
      rewrite Hd in Hale.
      assert (Hsnd : bs'.*2 = bs.*2) by (eapply fr_binders_snd; [done|by apply AlId_Aligned|exact E1]).
      assert (Hnd1 : NoDup bs'.*1) by (apply bnames_NoDup_vars; rewrite Hb';
        apply NoDup_app in Hnd as (_ & _ & Hnd'); by apply NoDup_app in Hnd' as [? _]).
      destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6).
      intros [|i] k Hk; simpl in Hk; try done; injection Hk as <-.
      assert (Hch : vchild (MkVSt Γr Gn (u ++ sup1))
                      (MkTLabel RPattern (JPat (MkPJ Θ s (MkTyCtx Γ Σ C) Ω (PClause K bs e) t Ω'))) 0 =
                    MkVSt (P ++ Γr) (bind_vars Gn bs') sup1) by (simpl; by rewrite E1).
      rewrite Hch.
      assert (Hbl : bind_locs Σ bs' = bind_locs Σ bs)
        by (unfold bind_locs; do 2 f_equal; exact (fmap_snd_eq lty_loc bs bs' Hsnd)).
      eapply VInv_ExpPrem; [exact Hp|]. simpl. split_and!.
      + split; [apply Forall_app; split; [rewrite HP; apply binder_pairs_SortOK|apply HId]|].
        intros a b [Hin|Hin]%elem_of_app Ha'.
        * pose proof (fr_binders_maps (λ a, a) (λ R, R) _ _ _ _ _ _ E1 (AlId_Aligned _ _ Halb) a b Hin Ha') as Hm.
          by rewrite psin_id in Hm.
        * by apply HId.
      + intros z t0 Hz Ht0. destruct (decide (z ∈ bs.*1)) as [Hin|Hout].
        * apply elem_of_list_lookup in Hin as (i & Hi). rewrite list_lookup_fmap in Hi.
          destruct (bs !! i) as [[z' tz]|] eqn:Hbi; [|done]. simpl in Hi. injection Hi as ->.
          destruct (lookup_lt_is_Some_2 bs' i) as [[w tw] Hbi']; [rewrite Hl; by eapply lookup_lt_Some|].
          rewrite (lookup_bind_vars_in Γ bs i z tz H4 Hbi) in Ht0. injection Ht0 as <-.
          assert (Htw : tw = tz).
          { assert (Hq : bs'.*2 !! i = bs.*2 !! i) by by rewrite Hsnd.
            rewrite !list_lookup_fmap, Hbi, Hbi' in Hq. by injection Hq. }
          subst tw. assert (Hw : ren_var (P ++ Γr) z = w).
          { unfold ren_var. rewrite HP, (ren_lookup_binder_pairs bs bs' Γr i z tz w tz H4 (eq_sym Hl) Hbi Hbi').
            done. }
          rewrite Hw. exact (lookup_bind_vars_in Gn bs' i w tz Hnd1 Hbi').
        * rewrite lookup_bind_vars_notin in Ht0 by done.
          assert (Hw : ren_var (P ++ Γr) z = ren_var Γr z).
          { unfold ren_var. rewrite HP, ren_lookup_app_notin; [done|]. apply binder_pairs_keys_var; [lia|done]. }
          rewrite Hw, lookup_bind_vars_notin.
          -- apply HA; [|done]. right. split; [done|]. intros b Hb. split; [|done].
             intros [= Hzb]. apply Hout. apply elem_of_list_fmap. by exists b.
          -- intros Hin. apply bnames_vars in Hin. rewrite Hb' in Hin.
             destruct (ren_var_cases Γr z (proj1 HId)) as [Hc|Hc].
             ++ rewrite Hc in Hin. apply (Hfs (NVar z)); [apply elem_of_app; by left|done|].
                apply elem_of_app. right. by apply (proj1 FreeIn_names).
             ++ apply NoDup_app in Hnd as (_ & Hd' & _). apply (Hd' _ Hc). apply elem_of_app. by left.
      + intros z t0 Hz. apply bind_vars_entries in Hz as [Hz|(b & Hb & <-)].
        * unfold bind_locs. apply elem_of_union_l. by apply (HB z).
        * rewrite <-Hbl. unfold bind_locs. apply elem_of_union_r. apply elem_of_list_to_set.
          apply elem_of_list_fmap. by exists b.
      + done.
      + rewrite fmap_app, HP, binder_pairs_rights, Hb' by lia.
        assert (Hp' : (u ++ Γr.*2) ++ sup1 ≡ₚ Γr.*2 ++ u ++ sup1) by solve_Permutation. by rewrite Hp'.
      + intros s0 Hs0 Hs2 Hin. apply (Hfs s0); [apply elem_of_app; by right|done|]. apply elem_of_app. by right.
    - destruct Hs as (s & Θ & [Γ Σ C] & Ω & v & pats & t & Ω' & ->).
      apply adequacy_Case in Hv as (Hr & Hlen & (k0 & Hk0 & Hv0 & H0) & Hks). simpl in HI.
      pose proof HI as (HId & HA & HB & Hal & Hnd & Hfs).
      intros [|i] k Hk.
      + rewrite Hk0 in Hk. injection Hk as <-. eapply VInv_ExpPrem; [exact H0|].
        eapply VInvE_sub; [exact HI| | |apply AlId_nil]; intros n Hn; simpl; [apply elem_of_app; by left|by left].
      + destruct (lookup_lt_is_Some_2 pats i) as [p0 Hp0]; [apply lookup_lt_Some in Hk; lia|].
        destruct (Hks i p0 k Hp0 Hk) as (Hv1 & H1).
        change (vchild _ _ (S i)) with (MkVSt Γr Gn (csup pats i sup)).
        eapply VInv_PatPrem; [exact H1|]. simpl. split_and!.
        * done.
        * intros z t0 Hz Ht0. apply HA; [|done]. exact (FreeIn_case_clause (NVar z) v pats i p0 Hp0 Hz).
        * done.
        * by apply AlId_clause.
        * unfold csup. by apply NoDup_drop_sup.
        * intros s0 Hs0 Hs2 Hin. apply (Hfs s0); [by eapply elem_of_drop_sup|done|].
          exact (pat_names_case v pats i p0 s0 Hp0 Hin).
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & R & τ & e & t & Ω' & ->).
      apply adequacy_Start in Hv as (Hr & k0 & -> & Hv0 & Hp). simpl in HI.
      destruct (letloc_subj Γr Gn Γ Σ sup l (LStart R τ) e _ _ HI) as (sup1 & e0' & s' & -> & _ & _).
      intros [|i] k Hk; simpl in Hk; try done; injection Hk as <-.
      change (vchild _ _ 0) with (MkVSt ((NAtom (loc_atom l), NAtom (loc_atom l)) :: Γr) Gn sup1).
      eapply VInv_ExpPrem; [exact Hp|]. exact (letloc_child Γr Gn Γ Σ sup1 l (LStart R τ) e HI).
    - destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l & l' & K & e & t & Ω' & ->).
      apply adequacy_Tags in Hv as (Hr & k0 & -> & Hv0 & Hp). simpl in HI.
      destruct (letloc_subj Γr Gn Γ Σ sup l (LAdvTags l' K) e _ _ HI) as (sup1 & e0' & s' & -> & _ & _).
      intros [|i] k Hk; simpl in Hk; try done; injection Hk as <-.
      change (vchild _ _ 0) with (MkVSt ((NAtom (loc_atom l), NAtom (loc_atom l)) :: Γr) Gn sup1).
      eapply VInv_ExpPrem; [exact Hp|]. exact (letloc_child Γr Gn Γ Σ sup1 l (LAdvTags l' K) e HI).
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & l' & K & jj & t0 & e & t & Ω' & ->).
      apply adequacy_Field in Hv as (Hr & k0 & -> & Hv0 & Hp). simpl in HI.
      destruct (letloc_subj Γr Gn Γ Σ sup l (LAdvField l' K jj t0) e _ _ HI) as (sup1 & e0' & s' & -> & _ & _).
      intros [|i] k Hk; simpl in Hk; try done; injection Hk as <-.
      change (vchild _ _ 0) with (MkVSt ((NAtom (loc_atom l), NAtom (loc_atom l)) :: Γr) Gn sup1).
      eapply VInv_ExpPrem; [exact Hp|]. exact (letloc_child Γr Gn Γ Σ sup1 l (LAdvField l' K jj t0) e HI).
    - destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & t' & e & t & Ω' & ->).
      apply adequacy_After in Hv as (Hr & k0 & -> & Hv0 & Hp). simpl in HI.
      destruct (letloc_subj Γr Gn Γ Σ sup l (LAfter t') e _ _ HI) as (sup1 & e0' & s' & -> & _ & _).
      intros [|i] k Hk; simpl in Hk; try done; injection Hk as <-.
      change (vchild _ _ 0) with (MkVSt ((NAtom (loc_atom l), NAtom (loc_atom l)) :: Γr) Gn sup1).
      eapply VInv_ExpPrem; [exact Hp|]. exact (letloc_child Γr Gn Γ Σ sup1 l (LAfter t') e HI).
    - destruct Hs as (A2 & U2 & Θ & [Γ Σ C] & A & N & U & R & τa & e & t & Ω' & ->).
      apply adequacy_LetRegion in Hv as (Hr & k0 & -> & Hv0 & Hp). simpl in HI.
      destruct (letregion_subj Γr Gn Γ Σ sup R τa e _ _ HI) as (sup1 & e0' & s' & -> & _ & _).
      intros [|i] k Hk; simpl in Hk; try done; injection Hk as <-.
      change (vchild _ _ 0) with (MkVSt ((NRegion R, NRegion R) :: Γr) Gn sup1).
      eapply VInv_ExpPrem; [exact Hp|]. exact (letregion_child Γr Gn Γ Σ sup1 R τa e HI).
    - destruct Hs as (Nb & Θ & fd & ->). done.
    - destruct Hs as (R & L & Θ & P & t & Ω' & ->). done.
  Qed.

  (** Every node of the renamed tree, at a state satisfying the
      invariant. *)
  Theorem vt_nodes t st p lab :
    TValid DD FD t → VInv st (tconcl t) → label_at t p = Some lab →
    ∃ st', label_at (vt st t) p = Some (vlab st' lab) ∧ VInv st' (lconcl lab).
  Proof.
    revert t st. induction p as [|i p IH]; intros [lab0 ks] st Hv HI Hl.
    - unfold label_at in Hl. simpl in Hl. injection Hl as <-. exists st. rewrite vt_node. by split.
    - unfold label_at in Hl |- *. rewrite vt_node. simpl in Hl |- *. rewrite list_lookup_imap.
      destruct (ks !! i) as [k|] eqn:Hk; simpl in Hl |- *; [|done].
      apply (IH k); [by eapply TValid_child|by eapply vt_child_inv|done].
  Qed.
End nodes.
