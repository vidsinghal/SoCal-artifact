(** * D-LetLoc-Start: the step's data, the renaming bridge, and the atom action

    Lean [Results/PreservationLS.lean] ([AtomRen], [Adequate.letlocStart],
    [Expr.adeq_mapPos]) and [Results/LetlocSingly.lean].

    The operational reduct is the lexical [atom_rename L L_f e]
    ([SoCal.Prepare]): an inner binder of [L] would shadow. The pending
    author decision between the lexical and the textual readings is not
    resolved here. The derivation transformation is lem:rename-atom's
    textual [am_expr (repl L L_f)]. The two agree on [e] when no binder of
    [e] binds [L] ([atom_rename_textual]). That binder exclusion is derived
    from the source's binder discipline at the redex: [L] is the redex's own
    [letloc] binder, so it is no binder of [e] ([ls_binder_free]).

    - [ls_ren]: the atom action [ρ = L ↦ L_f] on located-type sets,
      constraint environments, allocation environments and located types,
      as the existing operations [am_locset], [am_cenv], [am_aenv] and
      [am_lty] at [repl L L_f].
    - [ls_sd], [StartStepOf]: D-LetLoc-Start's step data and their relation
      to the actual step. The step data are: no region allocated, no output
      location, the key [L_f^{R.ε}] bound at [start R τ], the atom [L_f]
      freshened, no write, and the row [PR_Start L_f R].
      - The step's [M''] fixes [L_f] ([StartStepOf_unique]): its one new
        key is [L_f^{R.ε}], which [M] does not hold. The relation records
        only that; the step's full freshness ([FreshForTransition]) is
        carried beside it.
    - The action fixes every component that does not name [L] ([am_*_fix]).
    - [ScopeDisc_am]: scope discipline moves along an atom map injective on
      the term's names.
    - [ExprAdq_am]: term adequacy moves along any atom map, since an atom
      map moves no position. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent
  Rename Results.Rename Prepare Results.Prepare Admission Results.Admission Dynamic Results.Dynamic Package
  AtomMap Results.AtomMap Results.AtomEquiv Results.SubstBridge Results.BinderScope.

(** ** The step's data *)

Definition ls_ren (L Lf : Atom) : Renaming :=
  MkRen (am_locset (repl L Lf)) (am_cenv (repl L Lf)) (am_aenv (repl L Lf)) (am_lty (repl L Lf)).

Definition ls_sd (L Lf : Atom) (R : Region) (τ : Ty) : StepData :=
  MkSD (ls_ren L Lf) [] None (Some (MkLoc Lf (MkPos R []), LStart R τ)) [Lf] [] None (PR_Start Lf R).

(** The step data of a D-LetLoc-Start contraction of [r] to [r'] taking [M]
    to [M']: [r = letloc L^{R.ε} = start R τ in e], [L_f^{R.ε}] the key the
    step adds to [M], [r'] the lexical renaming. *)
Definition StartStepOf (M M' : MEnv) (r r' : Expr) (sd : StepData) : Prop :=
  ∃ L R τ e Lf c, r = ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e ∧ M !! MkLoc Lf (MkPos R []) = None ∧
    M' = <[MkLoc Lf (MkPos R []) := c]> M ∧ r' = atom_rename L Lf e ∧ sd = ls_sd L Lf R τ.

Lemma menv_key_atom (M : MEnv) l c : M !! l = Some c → NAtom (loc_atom l) ∈ menv_names M.
Proof.
  intros Hl. unfold menv_names. apply elem_of_list_join. exists (loc_names l).
  split; [unfold loc_names; set_solver|]. apply elem_of_list_fmap. exists l. split; [done|].
  apply elem_of_list_fmap. exists (l, c). split; [done|]. by apply elem_of_map_to_list.
Qed.

Lemma StartStepOf_step DD FD Θ S M E L R τ e Θ' S' M' r' :
  BasicStep DD FD Θ S M E (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e) Θ' S' M' r' →
  ∃ Lf c, FreshForTransition Θ S M E (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e) FD (NAtom Lf) ∧
    Θ !! R = Some τ ∧ IsZeroCursor DD τ c ∧
    Θ' = Θ ∧ S' = S ∧ M' = <[MkLoc Lf (MkPos R []) := c]> M ∧ r' = atom_rename L Lf e ∧
    StartStepOf M M' (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e) r' (ls_sd L Lf R τ).
Proof.
  intros (L' & Lf & c & [= <-] & HΘ & Hc & Hf & -> & -> & -> & ->)%inv_start.
  exists Lf, c. split_and!; try done. exists L, R, τ, e, Lf, c. split_and!; try done.
  destruct (M !! MkLoc Lf (MkPos R [])) as [c0|] eqn:EM; [|done]. exfalso. apply (proj1 Hf).
  unfold transition_names. rewrite !elem_of_app. right. left. exact (menv_key_atom M _ c0 EM).
Qed.

(** The step's [M''] determines [L_f], and so the data. *)
Lemma StartStepOf_unique M M' r r' sd1 sd2 : StartStepOf M M' r r' sd1 → StartStepOf M M' r r' sd2 → sd1 = sd2.
Proof.
  intros (L & R & τ & e & Lf & c & -> & H1 & -> & _ & ->)
         (L' & R' & τ' & e' & Lf' & c' & Heq & H2 & HM & _ & ->).
  assert (L' = L ∧ R' = R ∧ τ' = τ ∧ e' = e) as (-> & -> & -> & ->)
    by (injection Heq; intros; subst; repeat split).
  clear Heq.
  destruct (decide (Lf = Lf')) as [<-|Hne]; [done|].
  assert (H : <[MkLoc Lf (MkPos R []) := c]> M !! MkLoc Lf (MkPos R []) =
              <[MkLoc Lf' (MkPos R []) := c']> M !! MkLoc Lf (MkPos R [])) by (by rewrite HM).
  rewrite lookup_insert, lookup_insert_ne in H by congruence. congruence.
Qed.

(** ** The lexical and the textual renaming *)

Lemma ls_binder_free l le e FD Lb Rb :
  SinglyBoundAgainst (ELetLoc l le e) FD Lb Rb → NAtom (loc_atom l) ∉ expr_binders e.
Proof.
  intros (Ha & _ & _ & _) Hb. unfold sb_atoms in Ha. simpl in Ha. apply NoDup_cons in Ha as [Hn _].
  apply Hn, elem_of_app. left. by apply elem_of_atoms_of.
Qed.

Theorem ls_textual l le e Lf FD Lb Rb :
  SinglyBoundAgainst (ELetLoc l le e) FD Lb Rb → atom_rename (loc_atom l) Lf e = am_expr (repl (loc_atom l) Lf) e.
Proof. intros H. by apply atom_rename_textual, (ls_binder_free l le e FD Lb Rb). Qed.

(** ** The atom action fixes what does not name [L] *)

Local Lemma fmap_id_pt {X} (g : X → X) (l : list X) : (∀ x, x ∈ l → g x = x) → g <$> l = l.
Proof.
  induction l as [|x l IH]; [done|]. intros H. rewrite fmap_cons, H by (by left). rewrite IH; [done|].
  intros y Hy. apply H. by right.
Qed.

Lemma am_val_id v : am_val (λ a, a) v = v.
Proof. destruct v; simpl; by rewrite ?am_loc_id. Qed.

Lemma am_expr_id : (∀ e, am_expr (λ a, a) e = e) ∧ (∀ p, am_pat (λ a, a) p = p).
Proof.
  apply (Expr_mutind (λ e, am_expr (λ a, a) e = e) (λ p, am_pat (λ a, a) p = p)); cbn [am_expr am_pat].
  - intros v. by rewrite am_val_id.
  - intros g locs args. rewrite !fmap_id_pt; [done| |]; intros x _; [apply am_val_id|apply am_loc_id].
  - intros K l args. rewrite am_loc_id, fmap_id_pt; [done|]. intros x _. apply am_val_id.
  - intros x t e1 e2 -> ->. by rewrite am_lty_id.
  - intros l le e ->. by rewrite am_loc_id, am_le_id.
  - intros R τ e ->. done.
  - intros v pats IH. rewrite am_val_id. f_equal. induction IH as [|p ps Hp _ IHps]; simpl; [done|]. by rewrite Hp, IHps.
  - intros K bs e ->. rewrite fmap_id_pt; [done|]. intros [x t] _. unfold am_binder. simpl. by rewrite am_lty_id.
Qed.

Section fix_L.
  Context (L Lf : Atom).
  Local Notation f := (repl L Lf).

  Lemma repl_off a : a ≠ L → f a = a.
  Proof. apply repl_other. Qed.

  Lemma am_name_fix n : n ≠ NAtom L → am_name f n = n.
  Proof. destruct n as [a| |]; simpl; intros Hn; [|done|done]. rewrite repl_off; [done|]. by intros ->. Qed.

  Lemma am_names_fix (l : list Name) : NAtom L ∉ l → am_name f <$> l = l.
  Proof.
    induction l as [|n l IH]; [done|]. intros Hn. rewrite fmap_cons, am_name_fix, IH; [done|set_solver|set_solver].
  Qed.

  Lemma am_loc_fix l : loc_atom l ≠ L → am_loc f l = l.
  Proof. intros H. destruct l as [a ρ]. unfold am_loc. simpl in *. by rewrite repl_off. Qed.

  Lemma am_lty_fix t : NAtom L ∉ lty_names t → am_lty f t = t.
  Proof.
    intros H. rewrite (am_lty_agree f (λ a, a)); [apply am_lty_id|]. intros a Ha. apply repl_off. by intros ->.
  Qed.

  Lemma am_tenv_fix Γ : NAtom L ∉ tenv_names Γ → am_tenv f Γ = Γ.
  Proof.
    intros H. rewrite (am_tenv_agree f (λ a, a)); [apply am_tenv_id|]. intros a Ha. apply repl_off. by intros ->.
  Qed.

  Lemma am_locset_fix X : NAtom L ∉ locset_names X → am_locset f X = X.
  Proof.
    intros H. rewrite (am_locset_agree f (λ a, a)); [apply am_locset_id|]. intros a Ha. apply repl_off. by intros ->.
  Qed.

  Lemma am_cenv_fix C : NAtom L ∉ cenv_names C → am_cenv f C = C.
  Proof.
    intros H. rewrite (am_cenv_agree f (λ a, a)); [apply am_cenv_id|]. intros a Ha. apply repl_off. by intros ->.
  Qed.

  Lemma am_expr_fix e : NAtom L ∉ expr_names e → am_expr f e = e.
  Proof.
    intros H. rewrite (am_expr_agree f (λ a, a)); [apply (proj1 am_expr_id)|]. intros a Ha. apply repl_off.
    by intros ->.
  Qed.
End fix_L.

(** ** Names and binders under an atom map *)

Section names.
  Context (f : Atom → Atom).

  Lemma lty_names_amf t : lty_names (am_lty f t) = am_name f <$> lty_names t.
  Proof. done. Qed.
  Lemma loc_names_amf l : loc_names (am_loc f l) = am_name f <$> loc_names l.
  Proof. done. Qed.
  Lemma le_names_amf le : locexpr_names (am_le f le) = am_name f <$> locexpr_names le.
  Proof. by destruct le. Qed.
  Lemma val_names_amf v : val_names (am_val f v) = am_name f <$> val_names v.
  Proof. by destruct v. Qed.

  Local Lemma mjoin_names {X} (nm nm' : X → list Name) (k : X → X) (l : list X) :
    (∀ x, nm' (k x) = am_name f <$> nm x) → mjoin (nm' <$> (k <$> l)) = am_name f <$> mjoin (nm <$> l).
  Proof.
    intros H. induction l as [|x l IH]; [done|]. rewrite !fmap_cons. simpl. rewrite fmap_app, IH, H. done.
  Qed.

  Local Lemma mjoin_map_names {X} (nm nm' : X → list Name) (k : X → X) (l : list X) :
    Forall (λ x, nm' (k x) = am_name f <$> nm x) l →
    mjoin (List.map nm' (List.map k l)) = am_name f <$> mjoin (List.map nm l).
  Proof. induction 1 as [|x l Hx _ IH]; [done|]. simpl. by rewrite fmap_app, IH, Hx. Qed.

  Theorem names_amf :
    (∀ e, expr_names (am_expr f e) = am_name f <$> expr_names e) ∧
    (∀ p, pat_names (am_pat f p) = am_name f <$> pat_names p).
  Proof.
    apply (Expr_mutind (λ e, expr_names (am_expr f e) = am_name f <$> expr_names e)
                       (λ p, pat_names (am_pat f p) = am_name f <$> pat_names p));
      cbn [am_expr am_pat expr_names pat_names].
    - intros v. apply val_names_amf.
    - intros g locs args. rewrite fmap_cons, fmap_app. f_equal. f_equal; apply mjoin_names; intros; [done|apply val_names_amf].
    - intros K l args. rewrite fmap_app. f_equal. apply mjoin_names. intros. apply val_names_amf.
    - intros x t e1 e2 H1 H2. by rewrite fmap_cons, !fmap_app, H1, H2.
    - intros l le e H. by rewrite !fmap_app, le_names_amf, H.
    - intros R τ e H. by rewrite fmap_cons, H.
    - intros v pats IH. rewrite fmap_app, val_names_amf. f_equal. apply mjoin_map_names.
      eapply Forall_impl; [exact IH|]. done.
    - intros K bs e H. rewrite fmap_app, H. f_equal. apply mjoin_names. intros [x t]. done.
  Qed.

  Theorem binders_amf :
    (∀ e, expr_binders (am_expr f e) = am_name f <$> expr_binders e) ∧
    (∀ p, pat_binders_names (am_pat f p) = am_name f <$> pat_binders_names p).
  Proof.
    apply (Expr_mutind (λ e, expr_binders (am_expr f e) = am_name f <$> expr_binders e)
                       (λ p, pat_binders_names (am_pat f p) = am_name f <$> pat_binders_names p));
      cbn [am_expr am_pat expr_binders pat_binders_names].
    - done.
    - done.
    - done.
    - intros x t e1 e2 H1 H2. by rewrite fmap_cons, fmap_app, H1, H2.
    - intros l le e H. by rewrite fmap_cons, H.
    - intros R τ e H. by rewrite fmap_cons, H.
    - intros v pats IH. apply mjoin_map_names. eapply Forall_impl; [exact IH|]. done.
    - intros K bs e H. rewrite fmap_app, H. f_equal. apply mjoin_names. intros [x t]. done.
  Qed.

  Lemma sort_am_name n : sort_of (am_name f n) = sort_of n.
  Proof. by destruct n. Qed.

  Definition AInj (ns : list Name) : Prop := ∀ n m, n ∈ ns → m ∈ ns → am_name f n = am_name f m → n = m.

  Lemma AInj_sub ns ms : AInj ms → ns ⊆ ms → AInj ns.
  Proof. intros H Hs n m Hn Hm. apply H; by apply Hs. Qed.

  Lemma ar_amf n l : n ∈ ar (am_name f <$> l) → ∃ m, m ∈ ar l ∧ n = am_name f m.
  Proof.
    intros (Hn & Hs)%scope_elem_of_ar. apply elem_of_list_fmap in Hn as (m & -> & Hm). exists m.
    split; [|done]. apply scope_elem_of_ar. split; [done|]. by rewrite sort_am_name in Hs.
  Qed.

  Lemma am_name_out ns ms n : AInj (ns ++ ms) → n ∈ ns → n ∉ ms → am_name f n ∉ am_name f <$> ms.
  Proof.
    intros Hi Hn Hnm (m & Hm & Hmm)%elem_of_list_fmap. apply Hnm.
    rewrite (Hi n m); [done|set_solver|set_solver|done].
  Qed.

  Local Lemma lookup_map_inv {X} (g : X → X) (l : list X) i y :
    List.map g l !! i = Some y → ∃ x, l !! i = Some x ∧ y = g x.
  Proof.
    revert i. induction l as [|x l IH]; intros [|i]; simpl; try done.
    - intros [= <-]. by exists x.
    - apply IH.
  Qed.

  Local Lemma lookup_fmap_inv {X} (g : X → X) (l : list X) i y : (g <$> l) !! i = Some y → ∃ x, l !! i = Some x ∧ y = g x.
  Proof. rewrite list_lookup_fmap. destruct (l !! i) as [x|]; simpl; [intros [= <-]; by exists x|done]. Qed.

  (** Scope discipline moves along [f] injective on the term's names. *)
  Theorem ScopeDisc_am :
    (∀ e, ScopeDisc e → AInj (expr_names e) → ScopeDisc (am_expr f e)) ∧
    (∀ p, ScopeDiscPat p → AInj (pat_names p) → ScopeDiscPat (am_pat f p)).
  Proof.
    destruct names_amf as [Hne Hnp]. destruct binders_amf as [Hbe Hbp].
    assert (Hbn : ∀ e n, n ∈ expr_binders e → n ∈ expr_names e) by (intros; by apply expr_binders_names).
    assert (Hbpn : ∀ p n, n ∈ pat_binders_names p → n ∈ pat_names p).
    { intros [K bs e0] n Hn. cbn [pat_binders_names pat_names] in *. apply elem_of_app in Hn as [Hn|Hn].
      - apply elem_of_app. left. apply elem_of_list_join in Hn as (l & Hn & Hl).
        apply elem_of_list_fmap in Hl as ([x t] & -> & Hb). apply elem_of_list_join.
        exists (NVar x :: lty_names t). split; [simpl in Hn; unfold lty_names, loc_names in *; set_solver|].
        apply elem_of_list_fmap. by exists (x, t).
      - apply elem_of_app. right. by apply Hbn. }
    apply (Expr_mutind (λ e, ScopeDisc e → AInj (expr_names e) → ScopeDisc (am_expr f e))
                       (λ p, ScopeDiscPat p → AInj (pat_names p) → ScopeDiscPat (am_pat f p))); simpl.
    - done.
    - done.
    - done.
    - intros x t e1 e2 IH1 IH2 (H1 & H2 & H3 & H4) Hi. split_and!.
      + apply IH1; [done|]. eapply AInj_sub; [exact Hi|set_solver].
      + apply IH2; [done|]. eapply AInj_sub; [exact Hi|set_solver].
      + intros n Hn. rewrite Hbe in Hn. apply ar_amf in Hn as (m & Hm & ->).
        destruct (H3 m Hm) as [Ht He]. apply scope_elem_of_ar in Hm as [Hm _]. apply Hbn in Hm.
        rewrite lty_names_amf, Hne. split; (eapply am_name_out; [|exact Hm|done]); eapply AInj_sub; try exact Hi; set_solver.
      + intros n Hn. rewrite Hbe in Hn. apply ar_amf in Hn as (m & Hm & ->).
        destruct (H4 m Hm) as [Ht He]. apply scope_elem_of_ar in Hm as [Hm _]. apply Hbn in Hm.
        rewrite lty_names_amf, Hne. split; (eapply am_name_out; [|exact Hm|done]); eapply AInj_sub; try exact Hi; set_solver.
    - intros l le e IH (H1 & H2 & H3) Hi. split_and!.
      + apply IH; [done|]. eapply AInj_sub; [exact Hi|set_solver].
      + rewrite le_names_amf. intros Ha. apply H2. apply elem_of_list_fmap in Ha as (m & Hm & Hin).
        assert (m = NAtom (loc_atom l)) as -> by (apply Hi; [set_solver|unfold loc_names; set_solver|done]). done.
      + intros n Hn. rewrite Hbe in Hn. apply ar_amf in Hn as (m & Hm & ->).
        destruct (H3 m Hm) as [Hl Hle]. apply scope_elem_of_ar in Hm as [Hm _]. apply Hbn in Hm.
        rewrite loc_names_amf, le_names_amf.
        split; (eapply am_name_out; [|exact Hm|done]); eapply AInj_sub; try exact Hi; set_solver.
    - intros R τ e IH (H1 & H2) Hi. split.
      + apply IH; [done|]. eapply AInj_sub; [exact Hi|set_solver].
      + intros n Hn Heq. rewrite Hbe in Hn. apply ar_amf in Hn as (m & Hm & ->).
        apply (H2 m Hm). apply Hi; [|by left|done]. apply scope_elem_of_ar in Hm as [Hm _]. apply Hbn in Hm. by right.
    - intros v pats IH (H1 & H2 & H3) Hi. split_and!.
      + clear H2 H3. induction IH as [|p ps Hp Hps IHps]; [done|]. destruct H1 as [Hp1 Hps1]. split.
        * apply Hp; [done|]. eapply AInj_sub; [exact Hi|]. simpl. set_solver.
        * apply IHps; [done|]. eapply AInj_sub; [exact Hi|]. simpl. set_solver.
      + intros i p' Hp' n Hn. apply lookup_map_inv in Hp' as (p & Hp & ->). rewrite Hbp in Hn.
        apply ar_amf in Hn as (m & Hm & ->). pose proof (H2 i p Hp m Hm) as Hv.
        apply scope_elem_of_ar in Hm as [Hm _]. apply Hbpn in Hm. rewrite val_names_amf.
        eapply am_name_out; [|exact Hm|done]. eapply AInj_sub; [exact Hi|].
        intros x Hx. apply elem_of_app in Hx as [Hx|Hx]; apply elem_of_app; [right|by left].
        apply elem_of_list_join. exists (pat_names p). split; [done|]. apply elem_of_list_In, in_map, elem_of_list_In.
        by eapply elem_of_list_lookup_2.
      + intros i j p' q' Hp' Hq' Hij n Hn. apply lookup_map_inv in Hp' as (p & Hp & ->).
        apply lookup_map_inv in Hq' as (q & Hq & ->). rewrite Hbp in Hn.
        apply ar_amf in Hn as (m & Hm & ->). pose proof (H3 i j p q Hp Hq Hij m Hm) as Hv.
        apply scope_elem_of_ar in Hm as [Hm _]. apply Hbpn in Hm. rewrite Hnp.
        assert (Hin : ∀ r k, pats !! k = Some r → pat_names r ⊆ expr_names (ECase v pats)).
        { intros r k Hr x Hx. simpl. apply elem_of_app. right. apply elem_of_list_join. exists (pat_names r).
          split; [done|]. apply elem_of_list_In, in_map, elem_of_list_In. by eapply elem_of_list_lookup_2. }
        eapply am_name_out; [|exact Hm|done]. eapply AInj_sub; [exact Hi|].
        intros x Hx. apply elem_of_app in Hx as [Hx|Hx]; [by apply (Hin p i)|by apply (Hin q j)].
    - intros K bs e IH (H1 & H2 & H3) Hi. split_and!.
      + apply IH; [done|]. eapply AInj_sub; [exact Hi|set_solver].
      + intros n Hn b' Hb'. rewrite Hbe in Hn. apply ar_amf in Hn as (m & Hm & ->).
        apply elem_of_list_fmap in Hb' as ([x t] & -> & Hb). unfold am_binder. simpl.
        pose proof (H2 m Hm (x, t) Hb) as Ht. simpl in Ht.
        apply scope_elem_of_ar in Hm as [Hm _]. apply Hbn in Hm. rewrite lty_names_amf.
        eapply am_name_out; [|exact Hm|done]. eapply AInj_sub; [exact Hi|].
        intros y Hy. apply elem_of_app in Hy as [Hy|Hy]; apply elem_of_app; [by right|left].
        apply elem_of_list_join. exists (NVar x :: lty_names t). split; [by right|]. apply elem_of_list_fmap.
        by exists (x, t).
      + intros i j b' c' Hb' Hc' Hij Ha. apply lookup_fmap_inv in Hb' as (b & Hb & ->).
        apply lookup_fmap_inv in Hc' as (c & Hc & ->). destruct b as [x t], c as [y s]. unfold am_binder in Ha.
        simpl in Ha. apply (H3 i j (x, t) (y, s) Hb Hc Hij). simpl.
        rewrite lty_names_amf in Ha. apply elem_of_list_fmap in Ha as (m & Hm & Hin).
        assert (Hb2 : NAtom (loc_atom (lty_loc t)) ∈ pat_names (PClause K bs e)).
        { apply elem_of_app. left. apply elem_of_list_join. exists (NVar x :: lty_names t).
          split; [unfold lty_names, loc_names; set_solver|]. apply elem_of_list_fmap. exists (x, t).
          split; [done|]. by eapply elem_of_list_lookup_2. }
        assert (Hc2 : m ∈ pat_names (PClause K bs e)).
        { apply elem_of_app. left. apply elem_of_list_join. exists (NVar y :: lty_names s).
          split; [by right|]. apply elem_of_list_fmap. exists (y, s). split; [done|]. by eapply elem_of_list_lookup_2. }
        assert (Heq : m = NAtom (loc_atom (lty_loc t))) by (apply Hi; [done|done|done]). by rewrite <-Heq.
  Qed.

  (** Term adequacy moves along any atom map: it reads positions and
      regions only. *)
  Section adq.
    Context (DD : Decls).

    Lemma LocAdq_am Θ l : LocAdq DD Θ l → LocAdq DD Θ (am_loc f l).
    Proof. done. Qed.
    Lemma LtyAdq_am Θ t : LtyAdq DD Θ t → LtyAdq DD Θ (am_lty f t).
    Proof. done. Qed.
    Lemma ValAdq_am Θ v : ValAdq DD Θ v → ValAdq DD Θ (am_val f v).
    Proof. by destruct v. Qed.
    Lemma LeAdq_am Θ le : LeAdq DD Θ le → LeAdq DD Θ (am_le f le).
    Proof. by destruct le. Qed.

    Theorem ExprAdq_am :
      (∀ e Θ, ExprAdq DD Θ e → ExprAdq DD Θ (am_expr f e)) ∧ (∀ p Θ, PatAdq DD Θ p → PatAdq DD Θ (am_pat f p)).
    Proof.
      apply (Expr_mutind (λ e, ∀ Θ, ExprAdq DD Θ e → ExprAdq DD Θ (am_expr f e))
                         (λ p, ∀ Θ, PatAdq DD Θ p → PatAdq DD Θ (am_pat f p)));
        cbn [ExprAdq PatAdq am_expr am_pat].
      - intros v Θ. apply ValAdq_am.
      - intros g locs args Θ [Hl Ha]. split; apply Forall_fmap; [rewrite Forall_forall in Hl |- *|rewrite Forall_forall in Ha |- *].
        + intros l Hin. exact (Hl l Hin).
        + intros v Hin. exact (ValAdq_am _ _ (Ha v Hin)).
      - intros K l args Θ [Hl Ha]. split; [done|]. apply Forall_fmap. rewrite Forall_forall in Ha |- *.
        intros v Hin. exact (ValAdq_am _ _ (Ha v Hin)).
      - intros x t e1 e2 IH1 IH2 Θ (Ht & H1 & H2). split_and!; [done|by apply IH1|by apply IH2].
      - intros l le e IH Θ (Hl & Hle & He). split_and!; [done|by apply LeAdq_am|by apply IH].
      - intros R τ e IH Θ (HR & Hd & He). split_and!; [done|done|by apply IH].
      - intros v pats IH Θ [Hv Hps]. split; [by apply ValAdq_am|]. clear Hv.
        induction IH as [|p ps Hp _ IHps]; [done|]. destruct Hps as [Hp0 Hps]. split; [by apply Hp|by apply IHps].
      - intros K bs e IH Θ [Hbs He]. split; [|by apply IH]. apply Forall_fmap. rewrite Forall_forall in Hbs |- *.
        intros [x t] Hin. by apply (Hbs (x, t)).
    Qed.
  End adq.
End names.

(** [repl L L_f] identifies no two names of a list not naming [L_f]. *)
Lemma AInj_repl L Lf (ns : list Name) : NAtom Lf ∉ ns → AInj (repl L Lf) ns.
Proof.
  intros Hf n m Hn Hm. destruct n as [a| |], m as [b| |]; simpl; try congruence.
  intros [= Hab]. f_equal. apply (repl_inj_off L Lf); [intros ->; done|intros ->; done|done].
Qed.

(** ** Allocation environments under any atom map *)

Section aenv.
  Context (f : Atom → Atom).

  Lemma am_aenv_proper_g A1 A2 : AEnvEq A1 A2 → AEnvEq (am_aenv f A1) (am_aenv f A2).
  Proof.
    intros H R. rewrite !lookup_am_aenv. specialize (H R).
    destruct (A1 !! R) as [[|F1]|], (A2 !! R) as [[|F2]|]; simpl in *; try done.
    intros π. unfold am_fam. by rewrite H.
  Qed.

  Lemma am_aenv_insert_g A R s : am_aenv f (<[R := s]> A) = <[R := am_state f s]> (am_aenv f A).
  Proof. apply fmap_insert. Qed.

  Context (DD : Decls) (Θ : Theta).

  Lemma Observe_amg A R π o : Observe DD Θ A R π o → Observe DD Θ (am_aenv f A) R π (am_obs f o).
  Proof.
    intros (τR & HR & Hp & [(HA & ->)|(F & L & HA & HF & ->)]); exists τR; split_and!; try done.
    - left. rewrite lookup_am_aenv, HA. done.
    - right. exists (am_fam f F), (f L). rewrite lookup_am_aenv, HA. split_and!; [done| |done].
      unfold am_fam. by rewrite HF.
  Qed.

  Lemma Observe_amg_inv A R π o' :
    Observe DD Θ (am_aenv f A) R π o' → ∃ o, Observe DD Θ A R π o ∧ o' = am_obs f o.
  Proof.
    intros (τR & HR & Hp & [(HA & ->)|(F & L & HA & HF & ->)]); rewrite lookup_am_aenv in HA;
      destruct (A !! R) as [[|F0]|] eqn:E; simpl in HA; try done.
    - exists OPhi. split; [|done]. exists τR. split_and!; [done|done|]. by left.
    - injection HA as <-. unfold am_fam in HF. destruct (F0 π) as [L0|] eqn:EF; simpl in HF; [|done].
      injection HF as <-. exists (OLoc (MkLoc L0 (MkPos R π))). split; [|done].
      exists τR. split_and!; [done|done|]. right. by exists F0, L0.
  Qed.

  Lemma am_fam_const_g τ L : FamEq (am_fam f (fam_const DD τ L)) (fam_const DD τ (f L)).
  Proof. intros π. unfold am_fam, fam_const. by destruct (decide _). Qed.
End aenv.

(** At an allocation environment carrying no [L], [repl L L_f] is the
    identity up to pointwise equality. *)
Lemma am_aenv_fix L Lf A : ¬ AEnvOcc A (NAtom L) → AEnvEq (am_aenv (repl L Lf) A) A.
Proof.
  intros H R. rewrite lookup_am_aenv. destruct (A !! R) as [[|F]|] eqn:E; simpl; try done.
  intros π. unfold am_fam. destruct (F π) as [a|] eqn:EF; simpl; [|done]. rewrite repl_other; [done|].
  intros ->. apply H. exists R, (Started F). split; [done|]. right. by exists π, L.
Qed.
