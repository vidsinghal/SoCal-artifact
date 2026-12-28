(** * Binder scope at derivation addresses

    def:singlybound's scope discipline ([ScopeDisc], [SoCal.Prepare]) read
    at the addresses of a valid derivation. Each node's subject (an
    expression or a clause, [jsubj]) is a subterm of its parent's
    ([child_subject]: the argument values of T-App and T-DataConstructor,
    the two sides of T-Let, a [letloc]'s or [letregion]'s continuation,
    T-Case's scrutinee and clauses, a clause's body), so names, binders and
    scope descend ([desc_subject]).

    A node's own names ([s_own]) are the names its subject carries outside
    its premises' subjects: a [letloc]'s location expression and its
    location's region, a constructor's destination, a call's function and
    location vector, a [let]'s variable and annotation, a [letregion]'s
    region, a clause's binders, a value. A [letloc]'s own bound atom is not
    among them.

    - [scope_own] (Lean [DNode.scope_own]): a node whose own names include
      an atom a [letloc] [B] binds stands inside [B]'s continuation, at an
      address [a_B ++ 0 :: r].
    - [letloc_unique] (Lean [DNode.binder_unique]): two [letloc] nodes
      binding one atom are one node.

    Both read the root subject's scope discipline only: a nested rebinding
    is excluded because names bound in a [letloc]'s continuation avoid its
    location; sibling subjects (a [let]'s two sides, two clauses, a clause
    and the scrutinee) name none of each other's binders. Clause binders,
    [letloc] binders and region binders stay apart: [letloc_entry] reads
    [letloc] subjects only, and the scope facts are read per kind of
    binding occurrence. Occurrences are addresses, never names alone:
    equal subterms at distinct addresses are distinct nodes. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Syntax Names Results.Names Rename Envs Traversal Deriv Results.Deriv Typing
  Results.Typing Prepare Admission Results.Admission Results.AllocDomain Results.OutputAtoms Flow Results.Flow
  Results.CEnv Results.Nursery Results.ClaimFlow.

(** ** Subjects *)

Inductive Subj := SExp (e : Expr) | SPat (p : Pat).

Definition jsubj (J : Judg) : option Subj :=
  match J with JExp j => Some (SExp (ej_e j)) | JPat j => Some (SPat (pj_pat j)) | _ => None end.

Definition s_names (s : Subj) : list Name := match s with SExp e => expr_names e | SPat p => pat_names p end.
Definition s_binders (s : Subj) : list Name :=
  match s with SExp e => expr_binders e | SPat p => pat_binders_names p end.
Definition s_scope (s : Subj) : Prop := match s with SExp e => ScopeDisc e | SPat p => ScopeDiscPat p end.

(** The names a subject carries outside its premises' subjects. *)
Definition s_own (s : Subj) : list Name :=
  match s with
  | SExp (EVal v) => val_names v
  | SExp (EApp f locs _) => NVar f :: mjoin (loc_names <$> locs)
  | SExp (EData _ l _) => loc_names l
  | SExp (ELet x t _ _) => NVar x :: lty_names t
  | SExp (ELetLoc l le _) => pos_names (loc_pos l) ++ locexpr_names le
  | SExp (ELetRegion R _ _) => [NRegion R]
  | SExp (ECase _ _) => []
  | SPat (PClause _ bs _) => mjoin ((λ b : Var * LTy, NVar b.1 :: lty_names b.2) <$> bs)
  end.

(** The [i]-th premise's subject. *)
Definition SubChild (s : Subj) (i : nat) (s' : Subj) : Prop :=
  match s with
  | SExp (EVal _) => False
  | SExp (EApp _ _ args) => ∃ v, args !! i = Some v ∧ s' = SExp (EVal v)
  | SExp (EData _ _ args) => ∃ v, args !! i = Some v ∧ s' = SExp (EVal v)
  | SExp (ELet _ _ e1 e2) => (i = 0 ∧ s' = SExp e1) ∨ (i = 1 ∧ s' = SExp e2)
  | SExp (ELetLoc _ _ e0) => i = 0 ∧ s' = SExp e0
  | SExp (ELetRegion _ _ e0) => i = 0 ∧ s' = SExp e0
  | SExp (ECase v pats) => (i = 0 ∧ s' = SExp (EVal v)) ∨ ∃ a p, i = S a ∧ pats !! a = Some p ∧ s' = SPat p
  | SPat (PClause _ _ e) => i = 0 ∧ s' = SExp e
  end.

(** ** Syntactic facts *)

Lemma scope_elem_of_ar n ns : n ∈ ar ns ↔ n ∈ ns ∧ sort_of n ≠ 2.
Proof. unfold ar. rewrite elem_of_list_filter. tauto. Qed.

Lemma ar_nil_false n : n ∈ ar [] → False.
Proof. by intros [?%elem_of_nil _]%scope_elem_of_ar. Qed.

Lemma ar_app ns ms : ar (ns ++ ms) = ar ns ++ ar ms.
Proof. unfold ar. by rewrite filter_app. Qed.

Lemma mjoin_map_elem {A} (f : A → list Name) (xs : list A) n x : x ∈ xs → n ∈ f x → n ∈ mjoin (List.map f xs).
Proof.
  induction xs as [|y xs IH]; [by intros ?%elem_of_nil|]. simpl. intros Hx Hn. apply elem_of_app.
  apply elem_of_cons in Hx as [->|Hx]; [by left|right; by apply IH].
Qed.

Lemma mjoin_map_inv {A} (f : A → list Name) (xs : list A) n : n ∈ mjoin (List.map f xs) → ∃ x, x ∈ xs ∧ n ∈ f x.
Proof.
  induction xs as [|y xs IH]; simpl; [by intros ?%elem_of_nil|]. intros [Hn|Hn]%elem_of_app.
  - exists y. split; [left|done].
  - destruct (IH Hn) as (x & Hx & Hn'). exists x. split; [by right|done].
Qed.

Lemma mjoin_fmap_elem {A} (f : A → list Name) (xs : list A) n x : x ∈ xs → n ∈ f x → n ∈ mjoin (f <$> xs).
Proof. intros Hx Hn. apply elem_of_list_join. exists (f x). split; [done|]. by apply elem_of_list_fmap_1. Qed.

Lemma val_binders_nil v : expr_binders (EVal v) = [].
Proof. done. Qed.

Lemma subj_sub_names s i s' n : SubChild s i s' → n ∈ s_names s' → n ∈ s_names s.
Proof.
  destruct s as [[v|f locs args|K l args|x t e1 e2|l le e0|R τ e0|v pats]|[K bs e]]; simpl; try done.
  - intros (v & Hv & ->) Hn. simpl in Hn. right. apply elem_of_app. right.
    by apply (mjoin_fmap_elem _ _ _ v); [eapply elem_of_list_lookup_2|].
  - intros (v & Hv & ->) Hn. simpl in Hn. do 2 right.
    by apply (mjoin_fmap_elem _ _ _ v); [eapply elem_of_list_lookup_2|].
  - intros [[-> ->]|[-> ->]] Hn; simpl in *; set_solver.
  - intros [-> ->] Hn. simpl in *. set_solver.
  - intros [-> ->] Hn. simpl in *. set_solver.
  - intros [[-> ->]|(a & p & -> & Hp & ->)] Hn; simpl in Hn; apply elem_of_app; [by left|right].
    by apply (mjoin_map_elem _ _ _ p); [eapply elem_of_list_lookup_2|].
  - intros [-> ->] Hn. simpl in *. set_solver.
Qed.

Lemma sub_binders s i s' n : SubChild s i s' → n ∈ s_binders s' → n ∈ s_binders s.
Proof.
  destruct s as [[v|f locs args|K l args|x t e1 e2|l le e0|R τ e0|v pats]|[K bs e]]; simpl; try done.
  - by intros (v & _ & ->).
  - by intros (v & _ & ->).
  - intros [[-> ->]|[-> ->]] Hn; simpl in Hn; right; rewrite elem_of_app; tauto.
  - intros [-> ->] Hn. by right.
  - intros [-> ->] Hn. by right.
  - intros [[-> ->]|(a & p & -> & Hp & ->)] Hn; simpl in Hn; [by apply elem_of_nil in Hn|].
    by apply (mjoin_map_elem _ _ _ p); [eapply elem_of_list_lookup_2|].
  - intros [-> ->] Hn. apply elem_of_app. by right.
Qed.

(** The scope discipline of the clauses of a [case]. *)
Lemma scope_pats pats a p :
  (fix go (ps : list Pat) : Prop := match ps with [] => True | p :: ps' => ScopeDiscPat p ∧ go ps' end) pats →
  pats !! a = Some p → ScopeDiscPat p.
Proof.
  revert a. induction pats as [|q pats IH]; intros a; [done|]. intros [Hq Hg] Ha.
  destruct a as [|a]; simpl in Ha; [by injection Ha as <-|]. by apply (IH a).
Qed.

Lemma sub_scope s i s' : SubChild s i s' → s_scope s → s_scope s'.
Proof.
  destruct s as [[v|f locs args|K l args|x t e1 e2|l le e0|R τ e0|v pats]|[K bs e]]; simpl; try done.
  - by intros (v & _ & ->).
  - by intros (v & _ & ->).
  - intros [[-> ->]|[-> ->]]; simpl; tauto.
  - intros [-> ->]. simpl. tauto.
  - intros [-> ->]. simpl. tauto.
  - intros [[-> ->]|(a & p & -> & Hp & ->)] (Hg & _ & _); simpl; [done|]. by apply (scope_pats pats a p).
  - intros [-> ->]. simpl. tauto.
Qed.

(** Sibling subjects name none of each other's binders. *)
Lemma sub_sibling s i j s1 s2 n :
  s_scope s → SubChild s i s1 → SubChild s j s2 → i ≠ j → n ∈ ar (s_binders s1) → n ∉ s_names s2.
Proof.
  destruct s as [[v|f locs args|K l args|x t e1 e2|l le e0|R τ e0|v pats]|[K bs e]]; simpl; try done.
  - intros _ (v & _ & ->). simpl. by intros _ _ []%ar_nil_false.
  - intros _ (v & _ & ->). simpl. by intros _ _ []%ar_nil_false.
  - intros (_ & _ & H1 & H2) [[-> ->]|[-> ->]] [[-> ->]|[-> ->]] Hij; try done; simpl; intros Hn.
    + exact (proj2 (H1 n Hn)).
    + exact (proj2 (H2 n Hn)).
  - intros _ [-> _] [-> _]. done.
  - intros _ [-> _] [-> _]. done.
  - intros (_ & H1 & H2) [[-> ->]|(a & p & -> & Hp & ->)] [[-> ->]|(b & q & -> & Hq & ->)] Hij; simpl.
    + done.
    + by intros []%ar_nil_false.
    + intros Hn. exact (H1 a p Hp n Hn).
    + intros Hn. apply (H2 a b p q Hp Hq); [congruence|done].
  - intros _ [-> _] [-> _]. done.
Qed.

(** A subject's own names are not bound by its premises. *)
Lemma own_names_sub s n : n ∈ s_own s → n ∈ s_names s.
Proof.
  destruct s as [[v|f locs args|K l args|x t e1 e2|l le e0|R τ e0|v pats]|[K bs e]]; simpl; intros Hn;
    try set_solver.
Qed.

Lemma own_child s i s' n : s_scope s → SubChild s i s' → n ∈ ar (s_binders s') → n ∉ s_own s.
Proof.
  destruct s as [[v|f locs args|K l args|x t e1 e2|l le e0|R τ e0|v pats]|[K bs e]]; simpl; try done.
  - intros _ (v & _ & ->). simpl. by intros []%ar_nil_false.
  - intros _ (v & _ & ->). simpl. by intros []%ar_nil_false.
  - intros (_ & _ & H1 & H2) [[-> ->]|[-> ->]]; simpl; intros Hn [Heq|Hn']%elem_of_cons;
      try (apply scope_elem_of_ar in Hn as [_ Hs]; subst; done);
      [exact (proj1 (H1 n Hn) Hn')|exact (proj1 (H2 n Hn) Hn')].
  - intros (_ & _ & H) [-> ->] Hn Hn'. destruct (H n Hn) as [H1 H2]. apply elem_of_cons in Hn' as [->|Hn'].
    + apply H1. unfold loc_names, pos_names. set_solver.
    + by apply H2.
  - intros (_ & H) [-> ->] Hn Hn'. apply elem_of_list_singleton in Hn'. by apply (H n Hn).
  - intros _ _ _ ?%elem_of_nil. done.
  - intros (_ & H & _) [-> ->] Hn Hn'. apply elem_of_list_join in Hn' as (ns & Hns & (b & -> & Hb)%elem_of_list_fmap).
    apply elem_of_cons in Hns as [->|Hns]; [apply scope_elem_of_ar in Hn as [_ ?]; done|]. exact (H n Hn b Hb Hns).
Qed.

(** A [letloc]'s binder: among its subject's names and binders, not its own
    names, not bound again in its continuation. *)
Lemma letloc_binder_names l le e0 : NAtom (loc_atom l) ∈ s_names (SExp (ELetLoc l le e0)).
Proof. simpl. by left. Qed.

Lemma letloc_binder_binders l le e0 : NAtom (loc_atom l) ∈ ar (s_binders (SExp (ELetLoc l le e0))).
Proof. apply scope_elem_of_ar. split; [by left|done]. Qed.

Lemma letloc_not_own l le e0 : s_scope (SExp (ELetLoc l le e0)) → NAtom (loc_atom l) ∉ s_own (SExp (ELetLoc l le e0)).
Proof.
  simpl. intros (_ & H & _) Hn. apply elem_of_cons in Hn as [Hn|Hn]; [done|]. by apply H.
Qed.

Lemma letloc_not_rebound l le e0 s' : s_scope (SExp (ELetLoc l le e0)) → SubChild (SExp (ELetLoc l le e0)) 0 s' →
  NAtom (loc_atom l) ∉ ar (s_binders s').
Proof. simpl. intros (_ & _ & H) [_ ->] Hn. apply (proj1 (H _ Hn)). by left. Qed.

(** ** At the tree *)

Section tree.
  Context {DD : Decls} {FD : list FunDecl}.

  (** Each premise's subject is the corresponding subterm. *)
  Theorem child_subject lab ks i k :
    TValid DD FD (RNode lab ks) → ExpClause (lconcl lab) → ks !! i = Some k →
    ∃ s s', jsubj (lconcl lab) = Some s ∧ jsubj (tconcl k) = Some s' ∧ SubChild s i s'.
  Proof.
    intros Hv He Hk. shapes Hv; simpl in He; try contradiction.
    - apply adequacy_Var in Hv as [_ ->]. by rewrite lookup_nil in Hk.
    - apply adequacy_ConcLoc in Hv as [_ ->]. by rewrite lookup_nil in Hk.
    - apply adequacy_App in Hv as (_ & Hlen & Hc).
      destruct (lookup_lt_is_Some_2 args i) as [v Hvi]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
      destruct (Hc i v k Hvi Hk) as (_ & a & l' & _ & _ & Hp). apply ExpPrem_inv in Hp as (? & ? & ? & ? & ? & -> & _).
      eexists _, _. split_and!; [reflexivity|reflexivity|]. by exists v.
    - apply adequacy_Data in Hv as (_ & Hlen & Hc).
      destruct (lookup_lt_is_Some_2 args i) as [v Hvi]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
      destruct (Hc i v k Hvi Hk) as (_ & H1 & H2).
      destruct (decide (i < num_factored τs (lty_ty t0))) as [Hm|Hm].
      + destruct (H1 Hm) as (τj & _ & Hp). apply ExpPrem_inv in Hp as (? & ? & ? & ? & ? & -> & _).
        eexists _, _. split_and!; [reflexivity|reflexivity|]. by exists v.
      + destruct (H2 ltac:(lia)) as (a & _ & Hp). apply ExpPrem_inv in Hp as (? & ? & ? & ? & ? & -> & _).
        eexists _, _. split_and!; [reflexivity|reflexivity|]. by exists v.
    - apply adequacy_Let in Hv as (k0 & k1 & -> & _ & _ & H0 & H1).
      apply ExpPrem_inv in H0 as (? & ? & ? & ? & ? & Hc0 & _). apply ExpPrem_inv in H1 as (? & ? & ? & ? & ? & Hc1 & _).
      destruct i as [|[|i]]; simpl in Hk; try done; injection Hk as <-; eexists _, _;
        (split_and!; [reflexivity|by rewrite Hc0 || rewrite Hc1|]); simpl; [left|right]; done.
    - apply adequacy_Pattern in Hv as (_ & k' & -> & _ & Hp). apply ExpPrem_inv in Hp as (? & ? & ? & ? & ? & Hc & _).
      destruct i as [|i]; simpl in Hk; [|by rewrite lookup_nil in Hk]. injection Hk as <-.
      eexists _, _. split_and!; [reflexivity|by rewrite Hc|]. done.
    - apply adequacy_Case in Hv as (_ & Hlen & (k0 & Hk0 & _ & Hp0) & Hc).
      destruct i as [|a].
      + rewrite Hk0 in Hk. injection Hk as <-. apply ExpPrem_inv in Hp0 as (? & ? & ? & ? & ? & Hc0 & _).
        eexists _, _. split_and!; [reflexivity|by rewrite Hc0|]. simpl. by left.
      + destruct (lookup_lt_is_Some_2 pats a) as [p Hpa]; [apply lookup_lt_Some in Hk; simpl in Hlen; lia|].
        destruct (Hc a p k Hpa Hk) as [_ Hp]. apply PatPrem_inv in Hp as (? & ? & ? & ? & ? & Hc0 & _).
        eexists _, _. split_and!; [reflexivity|by rewrite Hc0|]. simpl. right. by exists a, p.
    - apply adequacy_Start in Hv as (_ & k' & -> & _ & Hp). apply ExpPrem_inv in Hp as (? & ? & ? & ? & ? & Hc & _).
      destruct i as [|i]; simpl in Hk; [|by rewrite lookup_nil in Hk]. injection Hk as <-.
      eexists _, _. split_and!; [reflexivity|by rewrite Hc|]. done.
    - apply adequacy_Tags in Hv as (_ & k' & -> & _ & Hp). apply ExpPrem_inv in Hp as (? & ? & ? & ? & ? & Hc & _).
      destruct i as [|i]; simpl in Hk; [|by rewrite lookup_nil in Hk]. injection Hk as <-.
      eexists _, _. split_and!; [reflexivity|by rewrite Hc|]. done.
    - apply adequacy_Field in Hv as (_ & k' & -> & _ & Hp). apply ExpPrem_inv in Hp as (? & ? & ? & ? & ? & Hc & _).
      destruct i as [|i]; simpl in Hk; [|by rewrite lookup_nil in Hk]. injection Hk as <-.
      eexists _, _. split_and!; [reflexivity|by rewrite Hc|]. done.
    - apply adequacy_After in Hv as (_ & k' & -> & _ & Hp). apply ExpPrem_inv in Hp as (? & ? & ? & ? & ? & Hc & _).
      destruct i as [|i]; simpl in Hk; [|by rewrite lookup_nil in Hk]. injection Hk as <-.
      eexists _, _. split_and!; [reflexivity|by rewrite Hc|]. done.
    - apply adequacy_LetRegion in Hv as (_ & k' & -> & _ & Hp). apply ExpPrem_inv in Hp as (? & ? & ? & ? & ? & Hc & _).
      destruct i as [|i]; simpl in Hk; [|by rewrite lookup_nil in Hk]. injection Hk as <-.
      eexists _, _. split_and!; [reflexivity|by rewrite Hc|]. done.
  Qed.

  (** Names, binders and scope descend to every node. *)
  Theorem desc_subject a : ∀ t lab s s',
    TValid DD FD t → ExpClause (tconcl t) → jsubj (tconcl t) = Some s → label_at t a = Some lab →
    jsubj (lconcl lab) = Some s' →
    (∀ n, n ∈ s_names s' → n ∈ s_names s) ∧ (∀ n, n ∈ s_binders s' → n ∈ s_binders s) ∧ (s_scope s → s_scope s').
  Proof.
    induction a as [|i a IH]; intros [lab0 ks] lab s s' Hv He Hs Hl Hs'.
    - unfold label_at in Hl. simpl in Hl. injection Hl as <-. unfold tconcl in Hs. simpl in Hs. rewrite Hs in Hs'.
      injection Hs' as <-. done.
    - apply label_at_cons_inv in Hl as (k & Hk & Hl).
      destruct (child_subject lab0 ks i k Hv He Hk) as (s0 & s1 & Hs0 & Hs1 & Hsub).
      unfold tconcl in Hs. simpl in Hs. rewrite Hs in Hs0. injection Hs0 as <-.
      destruct (IH k lab s1 s' (TValid_child _ _ _ _ Hv Hk) (TValid_child_expclause _ _ _ _ Hv He Hk) Hs1 Hl Hs')
        as (H1 & H2 & H3).
      split_and!.
      + intros n Hn. by apply (subj_sub_names _ _ _ _ Hsub), H1.
      + intros n Hn. by apply (sub_binders _ _ _ _ Hsub), H2.
      + intros Hsc. by apply H3, (sub_scope _ _ _ Hsub).
  Qed.

  Definition own_names (lab : TLabel) (n : Name) : Prop := ∃ s, jsubj (lconcl lab) = Some s ∧ n ∈ s_own s.

  Lemma letloc_entry_subj lab l le : letloc_entry lab = Some (l, le) → ∃ e0, jsubj (lconcl lab) = Some (SExp (ELetLoc l le e0)).
  Proof.
    unfold letloc_entry. destruct (is_letloc_rule (lrule lab)); [|done].
    destruct (lconcl lab) as [[Θ G Ω e τ Ω']| | |]; try done. destruct e; try done. intros [= -> ->]. by eexists.
  Qed.

  (** The binder of a [letloc] at a strict descendant is bound in the
      premise containing it. *)
  Lemma desc_binder t i a k lab l le s' :
    TValid DD FD t → ExpClause (tconcl t) → rkids t !! i = Some k → label_at k a = Some lab →
    letloc_entry lab = Some (l, le) → jsubj (tconcl k) = Some s' → NAtom (loc_atom l) ∈ ar (s_binders s').
  Proof.
    destruct t as [lab0 ks]. intros Hv He Hk Hl Hle Hs'. simpl in Hk.
    destruct (letloc_entry_subj _ _ _ Hle) as [e0 He0].
    destruct (desc_subject a k lab s' _ (TValid_child _ _ _ _ Hv Hk) (TValid_child_expclause _ _ _ _ Hv He Hk) Hs' Hl He0)
      as (_ & H2 & _).
    apply scope_elem_of_ar. split; [apply H2; by left|done].
  Qed.

  (** A node naming a [letloc]-bound atom in its own names stands inside
      the binder's continuation. *)
  Theorem scope_own aB : ∀ t s labB l le a' lab',
    TValid DD FD t → ExpClause (tconcl t) → jsubj (tconcl t) = Some s → s_scope s →
    label_at t aB = Some labB → letloc_entry labB = Some (l, le) →
    label_at t a' = Some lab' → own_names lab' (NAtom (loc_atom l)) → ∃ r, a' = aB ++ 0 :: r.
  Proof.
    induction aB as [|i aB IH]; intros [lab0 ks] s labB l le a' lab' Hv He Hs Hsc HlB Hle Hl' Hown.
    - unfold label_at in HlB. simpl in HlB. injection HlB as <-.
      destruct (letloc_entry_subj _ _ _ Hle) as [e0 He0]. unfold tconcl in Hs. simpl in Hs. rewrite Hs in He0.
      injection He0 as ->. destruct a' as [|j r].
      + unfold label_at in Hl'. simpl in Hl'. injection Hl' as <-. destruct Hown as (s0 & Hs0 & Hn).
        rewrite Hs in Hs0. injection Hs0 as <-. exfalso. exact (letloc_not_own l le e0 Hsc Hn).
      + apply label_at_cons_inv in Hl' as (k & Hk & _).
        destruct (child_subject _ _ _ _ Hv He Hk) as (s0 & s1 & Hs0 & _ & Hsub). unfold tconcl in Hs. rewrite Hs in Hs0.
        injection Hs0 as <-. destruct Hsub as [-> _]. by exists r.
    - apply label_at_cons_inv in HlB as (ki & Hki & HlB).
      destruct (child_subject _ _ _ _ Hv He Hki) as (s0 & si & Hs0 & Hsi & Hsubi).
      unfold tconcl in Hs. simpl in Hs. rewrite Hs in Hs0. injection Hs0 as <-.
      assert (Hb : NAtom (loc_atom l) ∈ ar (s_binders si)) by (exact (desc_binder _ i aB ki labB l le si Hv He Hki HlB Hle Hsi)).
      destruct a' as [|j r].
      + unfold label_at in Hl'. simpl in Hl'. injection Hl' as <-. destruct Hown as (s0 & Hs0 & Hn).
        unfold tconcl in Hs. rewrite Hs in Hs0. injection Hs0 as <-. exfalso. exact (own_child s i si _ Hsc Hsubi Hb Hn).
      + apply label_at_cons_inv in Hl' as (kj & Hkj & Hl').
        destruct (decide (j = i)) as [->|Hji].
        * rewrite Hki in Hkj. injection Hkj as <-.
          destruct (IH ki si labB l le r lab' (TValid_child _ _ _ _ Hv Hki) (TValid_child_expclause _ _ _ _ Hv He Hki) Hsi
            (sub_scope _ _ _ Hsubi Hsc) HlB Hle Hl' Hown) as [r' ->].
          by exists r'.
        * exfalso. destruct (child_subject _ _ _ _ Hv He Hkj) as (s0 & sj & Hs0 & Hsj & Hsubj).
          unfold tconcl in Hs. rewrite Hs in Hs0. injection Hs0 as <-.
          destruct Hown as (s' & Hs' & Hn).
          destruct (desc_subject r kj lab' sj s' (TValid_child _ _ _ _ Hv Hkj) (TValid_child_expclause _ _ _ _ Hv He Hkj)
            Hsj Hl' Hs') as (H1 & _ & _).
          apply (sub_sibling s i j si sj _ Hsc Hsubi Hsubj ltac:(congruence) Hb). by apply H1, own_names_sub.
  Qed.

  (** Two [letloc] nodes binding one atom are one node. *)
  Theorem letloc_unique a1 : ∀ t s a2 lab1 lab2 l1 le1 l2 le2,
    TValid DD FD t → ExpClause (tconcl t) → jsubj (tconcl t) = Some s → s_scope s →
    label_at t a1 = Some lab1 → letloc_entry lab1 = Some (l1, le1) →
    label_at t a2 = Some lab2 → letloc_entry lab2 = Some (l2, le2) → loc_atom l1 = loc_atom l2 → a1 = a2.
  Proof.
    (* the binder of a [letloc] at the root is not bound below it *)
    assert (Hroot : ∀ t s lab l le j r lab2 l2 le2,
      TValid DD FD t → ExpClause (tconcl t) → jsubj (tconcl t) = Some s → s_scope s →
      label_at t [] = Some lab → letloc_entry lab = Some (l, le) →
      label_at t (j :: r) = Some lab2 → letloc_entry lab2 = Some (l2, le2) → loc_atom l = loc_atom l2 → False).
    { intros [lab0 ks] s lab l le j r lab2 l2 le2 Hv He Hs Hsc Hl Hle Hl2 Hle2 Ha.
      unfold label_at in Hl. simpl in Hl. injection Hl as <-.
      destruct (letloc_entry_subj _ _ _ Hle) as [e0 He0]. unfold tconcl in Hs. simpl in Hs. rewrite Hs in He0.
      injection He0 as ->. apply label_at_cons_inv in Hl2 as (k & Hk & Hl2).
      destruct (child_subject _ _ _ _ Hv He Hk) as (s0 & s1 & Hs0 & Hs1 & Hsub). unfold tconcl in Hs. rewrite Hs in Hs0.
      injection Hs0 as <-. pose proof Hsub as [-> _].
      pose proof (desc_binder (RNode lab0 ks) 0 r k lab2 l2 le2 s1 Hv He Hk Hl2 Hle2 Hs1) as Hb. rewrite <-Ha in Hb.
      exact (letloc_not_rebound l le e0 s1 Hsc Hsub Hb). }
    induction a1 as [|i a1 IH]; intros t s a2 lab1 lab2 l1 le1 l2 le2 Hv He Hs Hsc Hl1 Hle1 Hl2 Hle2 Ha.
    - destruct a2 as [|j r]; [done|]. exfalso. exact (Hroot t s lab1 l1 le1 j r lab2 l2 le2 Hv He Hs Hsc Hl1 Hle1 Hl2 Hle2 Ha).
    - destruct a2 as [|j r].
      + exfalso. exact (Hroot t s lab2 l2 le2 i a1 lab1 l1 le1 Hv He Hs Hsc Hl2 Hle2 Hl1 Hle1 (eq_sym Ha)).
      + destruct t as [lab0 ks]. apply label_at_cons_inv in Hl1 as (ki & Hki & Hl1).
        apply label_at_cons_inv in Hl2 as (kj & Hkj & Hl2).
        destruct (child_subject _ _ _ _ Hv He Hki) as (s0 & si & Hs0 & Hsi & Hsubi).
        unfold tconcl in Hs. simpl in Hs. rewrite Hs in Hs0. injection Hs0 as <-.
        destruct (decide (j = i)) as [->|Hji].
        * rewrite Hki in Hkj. injection Hkj as <-. f_equal.
          exact (IH ki si r lab1 lab2 l1 le1 l2 le2 (TValid_child _ _ _ _ Hv Hki) (TValid_child_expclause _ _ _ _ Hv He Hki)
            Hsi (sub_scope _ _ _ Hsubi Hsc) Hl1 Hle1 Hl2 Hle2 Ha).
        * exfalso. destruct (child_subject _ _ _ _ Hv He Hkj) as (s0 & sj & Hs0 & Hsj & Hsubj).
          unfold tconcl in Hs. rewrite Hs in Hs0. injection Hs0 as <-.
          pose proof (desc_binder (RNode lab0 ks) i a1 ki lab1 l1 le1 si Hv He Hki Hl1 Hle1 Hsi) as Hb.
          destruct (letloc_entry_subj _ _ _ Hle2) as [e2 He2].
          destruct (desc_subject r kj lab2 sj _ (TValid_child _ _ _ _ Hv Hkj) (TValid_child_expclause _ _ _ _ Hv He Hkj)
            Hsj Hl2 He2) as (H1 & _ & _).
          apply (sub_sibling s i j si sj _ Hsc Hsubi Hsubj ltac:(congruence) Hb). rewrite Ha. apply H1.
          apply letloc_binder_names.
  Qed.
End tree.
