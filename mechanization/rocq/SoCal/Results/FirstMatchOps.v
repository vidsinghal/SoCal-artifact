(** * First-match operations and their agreement with the production ones

    The operations the former Lean mechanization used where Rocq's
    production rules reject a repeated name or resolve it the other way,
    and the facts that make them agree with the production operations on
    typed terms. They are a record: the source now defines the rules only
    where the domain names are distinct and the subject is clause-distinct
    (def:value-subst, def:freshen), and the aligned Lean relation carries
    the same guards. Production definitions are unchanged.

    The five cases (CORRESPONDENCE-HISTORY.md#reading-656):
    - repeated function parameters and repeated clause variables:
      production [vec_subst] rejects them; Lean's [vecSubst] answers the
      first ([vec_subst_fm], [lvec_subst]);
    - repeated quantified atoms: production [ls_atom]/[ls_pos] already
      answer the first, as Lean's [LocSubst.atomMap]/[targetPos] do; the
      difference is production D-App's [LSWF] premise (distinct roots),
      which the former Lean D-App did not have;
    - repeated clause annotation atoms: production D-Case asks
      [NoDup (binder_atoms bs)]; Lean's [Atom.renameVec] answers the first,
      as production [rn]'s [ren_lookup] already does;
    - repeated binders inside a subject: production [fr_binders] pushes a
      clause's binder pairs with the later binder on top
      (CORRESPONDENCE-HISTORY.md#reading-62); Lean's [freshenPats] looks a
      name up with [find?], so the first binder wins ([fr_binders_fm],
      [fr_fm], [freshen_fm]).

    Agreement under distinctness:
    - [vec_subst_fm_of], [vec_subst_of_fm]: the two maps agree, and with
      distinct names both are defined;
    - [freshen_fm_agree]: Freshen with the first binder winning is
      production Freshen on a subject whose clauses each bind distinct
      variables and distinct atoms ([ClND]);
    - [typing_clnd]: every typed expression, clause and declaration body
      has that property, from T-Pattern's own premises at each clause
      ([Rule_Pattern]), nested clauses included; [fundef_nodup]: a typed
      declaration's parameters and quantified atoms are distinct, from that
      declaration's own T-FunctionDef ([Rule_FunDef]).

    Lean's substitution ([Expr.substV], [Subst.lean]) is transcribed as
    [lsubst]: at a let or clause binder it drops the bound variables and
    renames, to [Var.freshFor] names, only the binders that a substituted
    value's variables would capture; it never renames an atom or region
    binder. [lsubst_vsub]: with every substituted value a location it is
    plain [vsub], at any subject (repeated clause binders included). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Syntax Names Rename Results.Rename Subst Results.Subst Prepare Envs Typing
  Results.Typing.
From SoCal Require Export Results.ClauseDistinct.

(** ** Substitution maps *)

(** [x⃗ ↦ v⃗] answering the first of repeated variables: equal lengths
    only. *)
Definition vec_subst_fm (xs : list Var) (vs : list Val) : option (gmap Var Val) :=
  if decide (length xs = length vs) then Some (list_to_map (zip xs vs)) else None.

Lemma vec_subst_fm_of xs vs θ : vec_subst xs vs = Some θ → vec_subst_fm xs vs = Some θ.
Proof.
  unfold vec_subst, vec_subst_fm. destruct (decide (_ ∧ _)) as [[Hl _]|]; [|done]. intros [= <-]. by rewrite decide_True.
Qed.

Lemma vec_subst_of_fm xs vs θ : NoDup xs → vec_subst_fm xs vs = Some θ → vec_subst xs vs = Some θ.
Proof.
  unfold vec_subst, vec_subst_fm. intros Hnd. destruct (decide (length xs = length vs)) as [Hl|]; [|done].
  intros [= <-]. by rewrite decide_True.
Qed.

(** Lean's [vecSubst xs vs] (first match), as a function. *)
Fixpoint lfind (l : list (Var * Val)) (y : Var) : option Val :=
  match l with [] => None | (x, v) :: l' => if decide (x = y) then Some v else lfind l' y end.

Definition lvec_subst (xs : list Var) (vs : list Val) : Var → option Val := lfind (zip xs vs).

Lemma lfind_list_to_map l y : lfind l y = (list_to_map l : gmap Var Val) !! y.
Proof.
  induction l as [|[x v] l IH]; simpl; [by rewrite lookup_empty|].
  destruct (decide (x = y)) as [->|Hne]; [by rewrite lookup_insert|]. by rewrite lookup_insert_ne.
Qed.

Lemma lvec_subst_lookup xs vs y : lvec_subst xs vs y = (list_to_map (zip xs vs) : gmap Var Val) !! y.
Proof. apply lfind_list_to_map. Qed.

(** Clause-distinct terms ([ClND]) and their typing lemmas are in
    [SoCal.Prepare] and [SoCal.Results.ClauseDistinct]. *)

(** ** Renaming contexts that answer alike *)

Definition RenEq (Γ1 Γ2 : Ren) : Prop := ∀ n, ren_lookup Γ1 n = ren_lookup Γ2 n.

Lemma RenEq_refl Γ : RenEq Γ Γ.
Proof. done. Qed.

Lemma RenEq_cons p Γ1 Γ2 : RenEq Γ1 Γ2 → RenEq (p :: Γ1) (p :: Γ2).
Proof. intros H n. destruct p as [a b]. simpl. by destruct (decide (a = n)). Qed.

Lemma ren_lookup_app_in L Γ a b : NoDup L.*1 → (a, b) ∈ L → ren_lookup (L ++ Γ) a = b.
Proof.
  induction L as [|[a' b'] L IH]; simpl; [by intros _ ?%not_elem_of_nil|].
  intros Hnd Hin. apply NoDup_cons in Hnd as [Hn Hnd]. destruct (decide (a' = a)) as [->|Hne].
  - apply elem_of_cons in Hin as [[= ->]|Hin]; [done|]. exfalso. apply Hn. apply elem_of_list_fmap. by exists (a, b).
  - apply elem_of_cons in Hin as [[= -> ->]|Hin]; [done|]. by apply IH.
Qed.

Lemma ren_lookup_app_notin L Γ a : a ∉ L.*1 → ren_lookup (L ++ Γ) a = ren_lookup Γ a.
Proof.
  induction L as [|[a' b'] L IH]; simpl; [done|]. intros Hn.
  rewrite decide_False by (intros ->; apply Hn; left). apply IH. intros Hin. apply Hn. by right.
Qed.

Lemma RenEq_perm L1 L2 Γ1 Γ2 : NoDup L2.*1 → L1 ≡ₚ L2 → RenEq Γ1 Γ2 → RenEq (L1 ++ Γ1) (L2 ++ Γ2).
Proof.
  intros Hnd Hp HΓ n. assert (Hnd1 : NoDup L1.*1) by (by rewrite Hp).
  destruct (decide (n ∈ L2.*1)) as [Hin|Hin].
  - apply elem_of_list_fmap in Hin as ([n' b] & -> & Hb). simpl.
    rewrite (ren_lookup_app_in L2 Γ2 n' b Hnd Hb). apply ren_lookup_app_in; [done|]. by rewrite Hp.
  - rewrite !ren_lookup_app_notin; [done|done|]. by rewrite Hp.
Qed.

Section ext.
  Context (Γ1 Γ2 : Ren) (H : RenEq Γ1 Γ2).
  Lemma ren_atom_ext L : ren_atom Γ1 L = ren_atom Γ2 L.
  Proof. unfold ren_atom. by rewrite H. Qed.
  Lemma ren_region_ext R : ren_region Γ1 R = ren_region Γ2 R.
  Proof. unfold ren_region. by rewrite H. Qed.
  Lemma ren_var_ext x : ren_var Γ1 x = ren_var Γ2 x.
  Proof. unfold ren_var. by rewrite H. Qed.
  Lemma ren_pos_ext ρ : ren_pos Γ1 ρ = ren_pos Γ2 ρ.
  Proof. unfold ren_pos. by rewrite ren_region_ext. Qed.
  Lemma ren_loc_ext l : ren_loc Γ1 l = ren_loc Γ2 l.
  Proof. unfold ren_loc. by rewrite ren_atom_ext, ren_pos_ext. Qed.
  Lemma ren_lty_ext t : ren_lty Γ1 t = ren_lty Γ2 t.
  Proof. unfold ren_lty. by rewrite ren_loc_ext. Qed.
  Lemma ren_le_ext le : ren_le Γ1 le = ren_le Γ2 le.
  Proof. destruct le; simpl; by rewrite ?ren_region_ext, ?ren_loc_ext, ?ren_lty_ext. Qed.
  Lemma ren_val_ext v : ren_val Γ1 v = ren_val Γ2 v.
  Proof. destruct v; simpl; by rewrite ?ren_var_ext, ?ren_loc_ext. Qed.
  Lemma ren_vals_ext (vs : list Val) : ren_val Γ1 <$> vs = ren_val Γ2 <$> vs.
  Proof. apply list_fmap_ext. intros; apply ren_val_ext. Qed.
  Lemma ren_locs_ext (ls : list Loc) : ren_loc Γ1 <$> ls = ren_loc Γ2 <$> ls.
  Proof. apply list_fmap_ext. intros; apply ren_loc_ext. Qed.
End ext.

(** ** Freshen with the first of a clause's repeated binders winning *)

(** As [fr_binders], with the earlier binder's pairs on top. *)
Fixpoint fr_binders_fm (Γ : Ren) (bs : list (Var * LTy)) (sup : list Name)
    : option (list (Var * LTy) * Ren * list Name) :=
  match bs with
  | [] => Some ([], [], sup)
  | (x, t) :: bs' =>
      '(nx, sup1) ← take (NVar x) sup;
      '(na, sup2) ← take (NAtom (loc_atom (lty_loc t))) sup1;
      '(bs'', P, sup3) ← fr_binders_fm Γ bs' sup2;
      Some ((as_var nx x, MkLTy (lty_ty t) (MkLoc (as_atom na (loc_atom (lty_loc t))) (ren_pos Γ (loc_pos (lty_loc t)))))
              :: bs'',
            [(NAtom (loc_atom (lty_loc t)), na); (NVar x, nx)] ++ P, sup3)
  end.

(** As [fr], at [fr_binders_fm]. *)
Fixpoint fr_fm (Γ : Ren) (e : Expr) (sup : list Name) {struct e} : option (Expr * list Name) :=
  match e with
  | EVal v => Some (EVal (ren_val Γ v), sup)
  | EApp f locs args => Some (EApp f (ren_loc Γ <$> locs) (ren_val Γ <$> args), sup)
  | EData K l args => Some (EData K (ren_loc Γ l) (ren_val Γ <$> args), sup)
  | ELet x t e1 e2 =>
      '(nx, sup1) ← take (NVar x) sup;
      '(e1', sup2) ← fr_fm Γ e1 sup1;
      '(e2', sup3) ← fr_fm ((NVar x, nx) :: Γ) e2 sup2;
      Some (ELet (as_var nx x) (ren_lty Γ t) e1' e2', sup3)
  | ELetLoc l le e0 =>
      '(na, sup1) ← take (NAtom (loc_atom l)) sup;
      '(e0', sup2) ← fr_fm ((NAtom (loc_atom l), na) :: Γ) e0 sup1;
      Some (ELetLoc (MkLoc (as_atom na (loc_atom l)) (ren_pos Γ (loc_pos l))) (ren_le Γ le) e0', sup2)
  | ELetRegion R τ e0 =>
      '(nr, sup1) ← take (NRegion R) sup;
      '(e0', sup2) ← fr_fm ((NRegion R, nr) :: Γ) e0 sup1;
      Some (ELetRegion (as_region nr R) τ e0', sup2)
  | ECase v pats =>
      '(pats', sup') ←
        (fix go (ps : list Pat) (s : list Name) : option (list Pat * list Name) :=
           match ps with
           | [] => Some ([], s)
           | p :: ps' => '(p', s1) ← fr_pat_fm Γ p s; '(ps'', s2) ← go ps' s1; Some (p' :: ps'', s2)
           end) pats sup;
      Some (ECase (ren_val Γ v) pats', sup')
  end
with fr_pat_fm (Γ : Ren) (p : Pat) (sup : list Name) {struct p} : option (Pat * list Name) :=
  match p with
  | PClause K bs e0 =>
      '(bs', P, sup1) ← fr_binders_fm Γ bs sup;
      '(e0', sup2) ← fr_fm (P ++ Γ) e0 sup1;
      Some (PClause K bs' e0', sup2)
  end.

Definition freshen_fm (sup : list Name) (e : Expr) : option Expr :=
  match fr_fm [] e sup with Some (e', []) => Some e' | _ => None end.

(** The binders' pair lists: the same pairs, in the other order. *)
Definition FrBindRel (o1 : option (list (Var * LTy) * Ren * list Name)) (o2 : option (list (Var * LTy) * Ren * list Name))
    : Prop :=
  match o1, o2 with
  | Some (b1, P1, s1), Some (b2, P2, s2) => b1 = b2 ∧ s1 = s2 ∧ P1 ≡ₚ P2
  | None, None => True
  | _, _ => False
  end.

Lemma fr_binders_fm_rel Γ1 Γ2 bs sup : RenEq Γ1 Γ2 → FrBindRel (fr_binders_fm Γ1 bs sup) (fr_binders Γ2 bs sup).
Proof.
  intros HΓ. revert sup. induction bs as [|[x t] bs IH]; intros sup; simpl; [done|].
  destruct (take (NVar x) sup) as [[nx sup1]|]; simpl; [|done].
  destruct (take _ sup1) as [[na sup2]|]; simpl; [|done].
  specialize (IH sup2). destruct (fr_binders_fm Γ1 bs sup2) as [[[b1 P1] s1]|], (fr_binders Γ2 bs sup2) as [[[b2 P2] s2]|];
    simpl in *; try done.
  destruct IH as (-> & -> & HP). rewrite (ren_pos_ext Γ1 Γ2 HΓ). split_and!; [done|done|].
  rewrite HP. by rewrite Permutation_app_comm.
Qed.

Lemma binder_pairs_keys bs bs' : length bs = length bs' → (binder_pairs bs bs').*1 ≡ₚ bnames bs.
Proof.
  revert bs'. induction bs as [|[x1 t1] bs IH]; intros [|[x2 t2] bs'] Hl; simpl in *; try done.
  rewrite fmap_app, (IH bs' ltac:(lia)), bnames_cons. rewrite Permutation_app_comm. simpl. apply perm_swap.
Qed.

Lemma bnames_perm bs : bnames bs ≡ₚ (NVar <$> bs.*1) ++ (NAtom <$> binder_atoms bs).
Proof.
  induction bs as [|[x t] bs IH]; [done|]. rewrite bnames_cons. simpl. constructor. rewrite IH.
  by rewrite Permutation_middle.
Qed.

Lemma bnames_NoDup bs : NoDup bs.*1 → NoDup (binder_atoms bs) → NoDup (bnames bs).
Proof.
  intros Hv Ha. rewrite bnames_perm. apply NoDup_app. split_and!.
  - apply NoDup_fmap; [intros ? ? [=]; done|done].
  - intros n Hn1 Hn2. apply elem_of_list_fmap in Hn1 as (? & -> & _). apply elem_of_list_fmap in Hn2 as (? & ? & _).
    discriminate.
  - apply NoDup_fmap; [intros ? ? [=]; done|done].
Qed.

Theorem fr_fm_agree :
  (∀ e Γ1 Γ2 sup, ClND e → RenEq Γ1 Γ2 → fr_fm Γ1 e sup = fr Γ2 e sup) ∧
  (∀ p Γ1 Γ2 sup, ClPat p → RenEq Γ1 Γ2 → fr_pat_fm Γ1 p sup = fr_pat Γ2 p sup).
Proof.
  apply (Expr_mutind
    (λ e, ∀ Γ1 Γ2 sup, ClND e → RenEq Γ1 Γ2 → fr_fm Γ1 e sup = fr Γ2 e sup)
    (λ p, ∀ Γ1 Γ2 sup, ClPat p → RenEq Γ1 Γ2 → fr_pat_fm Γ1 p sup = fr_pat Γ2 p sup)).
  - intros v Γ1 Γ2 sup _ H. simpl. by rewrite (ren_val_ext Γ1 Γ2 H).
  - intros f locs args Γ1 Γ2 sup _ H. simpl. by rewrite (ren_locs_ext Γ1 Γ2 H), (ren_vals_ext Γ1 Γ2 H).
  - intros K l args Γ1 Γ2 sup _ H. simpl. by rewrite (ren_loc_ext Γ1 Γ2 H), (ren_vals_ext Γ1 Γ2 H).
  - intros x t e1 e2 IH1 IH2 Γ1 Γ2 sup Hc H. inversion Hc; subst. simpl.
    destruct (take (NVar x) sup) as [[nx sup1]|]; simpl; [|done].
    rewrite (IH1 Γ1 Γ2 sup1) by done. destruct (fr Γ2 e1 sup1) as [[e1' sup2]|]; simpl; [|done].
    rewrite (IH2 _ ((NVar x, nx) :: Γ2) sup2) by (done || by apply RenEq_cons).
    by rewrite (ren_lty_ext Γ1 Γ2 H).
  - intros l le e0 IH Γ1 Γ2 sup Hc H. inversion Hc; subst. simpl.
    destruct (take _ sup) as [[na sup1]|]; simpl; [|done].
    rewrite (IH _ ((NAtom (loc_atom l), na) :: Γ2) sup1) by (done || by apply RenEq_cons).
    by rewrite (ren_pos_ext Γ1 Γ2 H), (ren_le_ext Γ1 Γ2 H).
  - intros R τ e0 IH Γ1 Γ2 sup Hc H. inversion Hc; subst. simpl.
    destruct (take _ sup) as [[nr sup1]|]; simpl; [|done].
    by rewrite (IH _ ((NRegion R, nr) :: Γ2) sup1) by (done || by apply RenEq_cons).
  - intros v pats IH Γ1 Γ2 sup Hc H. apply ClND_case in Hc. simpl. rewrite (ren_val_ext Γ1 Γ2 H).
    assert (Hgo : ∀ s,
      (fix go (ps : list Pat) (s : list Name) : option (list Pat * list Name) :=
         match ps with
         | [] => Some ([], s)
         | p :: ps' => '(p', s1) ← fr_pat_fm Γ1 p s; '(ps'', s2) ← go ps' s1; Some (p' :: ps'', s2)
         end) pats s =
      (fix go (ps : list Pat) (s : list Name) : option (list Pat * list Name) :=
         match ps with
         | [] => Some ([], s)
         | p :: ps' => '(p', s1) ← fr_pat Γ2 p s; '(ps'', s2) ← go ps' s1; Some (p' :: ps'', s2)
         end) pats s).
    { induction IH as [|p ps IHp _ IHps]; intros s; [done|]. apply Forall_cons in Hc as [Hp Hps].
      rewrite (IHp Γ1 Γ2 s Hp H). destruct (fr_pat Γ2 p s) as [[p' s1]|]; simpl; [|done].
      by rewrite (IHps Hps s1). }
    by rewrite Hgo.
  - intros K bs e0 IH Γ1 Γ2 sup Hc H. destruct Hc as (Hv & Ha & He). simpl.
    pose proof (fr_binders_fm_rel Γ1 Γ2 bs sup H) as Hrel.
    destruct (fr_binders_fm Γ1 bs sup) as [[[b1 P1] s1]|], (fr_binders Γ2 bs sup) as [[[b2 P2] s2]|] eqn:E2;
      simpl in Hrel; try done.
    destruct Hrel as (-> & -> & HP). simpl.
    destruct (fr_binders_spec _ _ _ _ _ _ E2) as (_ & _ & _ & _ & Hl & HPeq & _).
    assert (Hnd : NoDup P2.*1).
    { rewrite HPeq, binder_pairs_keys by lia. by apply bnames_NoDup. }
    by rewrite (IH _ (P2 ++ Γ2) s2 He (RenEq_perm _ _ _ _ Hnd HP H)).
Qed.

Theorem freshen_fm_agree sup e : ClND e → freshen_fm sup e = freshen sup e.
Proof. intros H. unfold freshen_fm, freshen. by rewrite (proj1 fr_fm_agree e [] [] sup H (RenEq_refl [])). Qed.

(** ** Lean's substitution, transcribed *)

Definition lval_vars (v : Val) : list Var := match v with VVar x => [x] | VLoc _ => [] end.

(** [Expr.allVars] (function names included at a call, as Lean has it). *)
Fixpoint lall_vars (e : Expr) : list Var :=
  match e with
  | EVal v => lval_vars v
  | EApp f _ vs => f :: mjoin (lval_vars <$> vs)
  | EData _ _ vs => mjoin (lval_vars <$> vs)
  | ELet x _ e1 e2 => x :: (lall_vars e1 ++ lall_vars e2)
  | ELetLoc _ _ e0 => lall_vars e0
  | ELetRegion _ _ e0 => lall_vars e0
  | ECase v ps => lval_vars v ++ mjoin (List.map lpat_all_vars ps)
  end
with lpat_all_vars (p : Pat) : list Var :=
  match p with PClause _ bs e0 => bs.*1 ++ lall_vars e0 end.

(** [Expr.freeVars]. *)
Fixpoint lfree_vars (e : Expr) : list Var :=
  match e with
  | EVal v => lval_vars v
  | EApp _ _ vs => mjoin (lval_vars <$> vs)
  | EData _ _ vs => mjoin (lval_vars <$> vs)
  | ELet x _ e1 e2 => lfree_vars e1 ++ filter (λ y, y ≠ x) (lfree_vars e2)
  | ELetLoc _ _ e0 => lfree_vars e0
  | ELetRegion _ _ e0 => lfree_vars e0
  | ECase v ps => lval_vars v ++ mjoin (List.map lpat_free_vars ps)
  end
with lpat_free_vars (p : Pat) : list Var :=
  match p with PClause _ bs e0 => filter (λ y, y ∉ bs.*1) (lfree_vars e0) end.

(** [Var.freshFor]: one past the largest index. *)
Definition var_fresh_for (avoid : list Var) : Var := MkVar (foldr max 0 (var_id <$> avoid) + 1).

Definition lsub_val (s : Var → option Val) (v : Val) : Val :=
  match v with VVar x => default (VVar x) (s x) | VLoc l => VLoc l end.

(** [rangeVars], [dropVars], [overlay]. *)
Definition range_vars (s : Var → option Val) (xs : list Var) : list Var :=
  mjoin ((λ y, default [] (lval_vars <$> s y)) <$> xs).
Definition drop_vars (s : Var → option Val) (xs : list Var) : Var → option Val :=
  λ y, if decide (y ∈ xs) then None else s y.
Definition overlay (t s : Var → option Val) : Var → option Val :=
  λ y, match t y with Some v => Some v | None => s y end.

(** [renameBinders]. *)
Fixpoint rename_binders (avoid cap : list Var) (xs : list Var) : list Var * (Var → option Val) :=
  match xs with
  | [] => ([], λ _, None)
  | x :: xs' =>
      if decide (x ∈ cap) then
        let x' := var_fresh_for avoid in
        let r := rename_binders (x' :: avoid) cap xs' in
        (x' :: r.1, λ y, if decide (y = x) then Some (VVar x') else r.2 y)
      else
        let r := rename_binders avoid cap xs' in
        (x :: r.1, λ y, if decide (y = x) then None else r.2 y)
  end.

(** [Expr.substV], [Pat.substV]. *)
Fixpoint lsubst (s : Var → option Val) (e : Expr) : Expr :=
  match e with
  | EVal v => EVal (lsub_val s v)
  | EApp f ls vs => EApp f ls (lsub_val s <$> vs)
  | EData K l vs => EData K l (lsub_val s <$> vs)
  | ELet x t e1 e2 =>
      let s2 := drop_vars s [x] in
      let cap := range_vars s2 (lfree_vars e2) in
      let r := rename_binders (x :: lall_vars e2 ++ cap) cap [x] in
      ELet (default x (head r.1)) t (lsubst s e1) (lsubst (overlay r.2 s2) e2)
  | ELetLoc l le e0 => ELetLoc l le (lsubst s e0)
  | ELetRegion R τ e0 => ELetRegion R τ (lsubst s e0)
  | ECase v ps => ECase (lsub_val s v) (List.map (lsubst_pat s) ps)
  end
with lsubst_pat (s : Var → option Val) (p : Pat) : Pat :=
  match p with
  | PClause K bs e0 =>
      let xs := bs.*1 in
      let s2 := drop_vars s xs in
      let cap := range_vars s2 (lfree_vars e0) in
      let r := rename_binders (xs ++ lall_vars e0 ++ cap) cap xs in
      PClause K (zip r.1 bs.*2) (lsubst (overlay r.2 s2) e0)
  end.

Definition LocValued (θ : gmap Var Val) : Prop := ∀ y v, θ !! y = Some v → ∃ l, v = VLoc l.

Lemma range_vars_nil s xs : (∀ y v, s y = Some v → ∃ l, v = VLoc l) → range_vars s xs = [].
Proof.
  intros Hs. unfold range_vars. induction xs as [|y xs IH]; [done|].
  change (default [] (lval_vars <$> s y) ++ mjoin ((λ y, default [] (lval_vars <$> s y)) <$> xs) = []).
  rewrite IH, app_nil_r. destruct (s y) as [v|] eqn:E; [|done]. destruct (Hs _ _ E) as [l ->]. done.
Qed.

Lemma rename_binders_nil avoid xs : (rename_binders avoid [] xs).1 = xs ∧ ∀ y, (rename_binders avoid [] xs).2 y = None.
Proof.
  revert avoid. induction xs as [|x xs IH]; intros avoid; simpl; [done|].
  try (rewrite decide_False by apply not_elem_of_nil). simpl. destruct (IH avoid) as [H1 H2]. split; [by rewrite H1|].
  intros y. destruct (decide (y = x)); [done|]. apply H2.
Qed.

Lemma lookup_foldr_delete (θ : gmap Var Val) xs y : foldr delete θ xs !! y = if decide (y ∈ xs) then None else θ !! y.
Proof.
  induction xs as [|x xs IH]. { cbn [foldr]. case_decide; [set_solver|done]. }
  cbn [foldr]. destruct (decide (y = x)) as [->|Hne].
  - rewrite decide_True by set_solver. apply lookup_delete_None. by left.
  - rewrite lookup_delete_ne by done. rewrite IH. do 2 case_decide; set_solver.
Qed.

Lemma LocValued_delete θ x : LocValued θ → LocValued (delete x θ).
Proof. intros H y v Hy. apply lookup_delete_Some in Hy as [_ Hy]. by apply (H y). Qed.

Lemma LocValued_foldr_delete θ xs : LocValued θ → LocValued (foldr delete θ xs).
Proof. intros H. induction xs as [|x xs IH]; [done|]. simpl. by apply LocValued_delete. Qed.

(** With location values only, Lean's substitution is [vsub]: no binder is
    renamed, and a clause drops every variable it binds, repeated or not. *)
Theorem lsubst_vsub :
  (∀ e s θ, (∀ y, s y = θ !! y) → LocValued θ → lsubst s e = vsub θ e) ∧
  (∀ p s θ, (∀ y, s y = θ !! y) → LocValued θ → lsubst_pat s p = vsub_pat θ p).
Proof.
  apply (Expr_mutind
    (λ e, ∀ s θ, (∀ y, s y = θ !! y) → LocValued θ → lsubst s e = vsub θ e)
    (λ p, ∀ s θ, (∀ y, s y = θ !! y) → LocValued θ → lsubst_pat s p = vsub_pat θ p)).
  - intros [x|l] s θ Hs _; simpl; [by rewrite Hs|done].
  - intros f locs args s θ Hs _. simpl. f_equal. apply list_fmap_ext. intros _ [x|l] _; simpl; [by rewrite Hs|done].
  - intros K l args s θ Hs _. simpl. f_equal. apply list_fmap_ext. intros _ [x|l'] _; simpl; [by rewrite Hs|done].
  - intros x t e1 e2 IH1 IH2 s θ Hs Hθ. simpl.
    assert (Hs2 : ∀ y, drop_vars s [x] y = delete x θ !! y).
    { intros y. unfold drop_vars. destruct (decide (y ∈ [x])) as [Hy|Hy].
      - apply elem_of_list_singleton in Hy as ->. by rewrite lookup_delete.
      - rewrite lookup_delete_ne by set_solver. apply Hs. }
    assert (Hloc : ∀ y v, drop_vars s [x] y = Some v → ∃ l, v = VLoc l).
    { intros y v Hy. rewrite Hs2 in Hy. by apply (LocValued_delete θ x Hθ y). }
    rewrite (range_vars_nil _ _ Hloc).
    rewrite decide_False by set_solver. simpl.
    rewrite (IH1 s θ Hs Hθ). f_equal. apply IH2; [|by apply LocValued_delete].
    intros y. unfold overlay. destruct (decide (y = x)); apply Hs2.
  - intros l le e0 IH s θ Hs Hθ. simpl. by rewrite (IH s θ).
  - intros R τ e0 IH s θ Hs Hθ. simpl. by rewrite (IH s θ).
  - intros v pats IH s θ Hs Hθ. simpl. f_equal.
    + destruct v; simpl; [by rewrite Hs|done].
    + induction IH as [|p ps IHp _ IHps]; [done|]. simpl. f_equal; [by apply IHp|exact IHps].
  - intros K bs e0 IH s θ Hs Hθ. simpl.
    assert (Hs2 : ∀ y, drop_vars s bs.*1 y = foldr delete θ bs.*1 !! y).
    { intros y. unfold drop_vars. rewrite lookup_foldr_delete. destruct (decide (y ∈ bs.*1)); [done|]. apply Hs. }
    assert (Hloc : ∀ y v, drop_vars s bs.*1 y = Some v → ∃ l, v = VLoc l).
    { intros y v Hy. rewrite Hs2 in Hy. by apply (LocValued_foldr_delete θ bs.*1 Hθ y). }
    rewrite (range_vars_nil _ _ Hloc).
    destruct (rename_binders_nil (bs.*1 ++ lall_vars e0 ++ []) bs.*1) as [H1 H2]. rewrite H1.
    rewrite zip_fst_snd. f_equal. apply IH; [|by apply LocValued_foldr_delete].
    intros y. unfold overlay. rewrite H2. apply Hs2.
Qed.

(** At a first-match map of location values. *)
Corollary lsubst_vec_vsub xs vs e :
  (∀ v, v ∈ vs → ∃ l, v = VLoc l) → lsubst (lvec_subst xs vs) e = vsub (list_to_map (zip xs vs)) e.
Proof.
  intros Hvs. apply (proj1 lsubst_vsub); [apply lvec_subst_lookup|].
  intros y v Hy. apply elem_of_list_to_map_2 in Hy. apply elem_of_zip_r in Hy. by apply Hvs.
Qed.
