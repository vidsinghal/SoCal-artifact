(** * Weakening the variable environment, complete-location set, consumable set and constraints

    lem:weaken-gs, lem:weaken-u and lem:weaken-c, proved together as one
    node-local transform of a typing tree ([wk_tree w]) at
    [w = (Γ₁, Σ₁, C₁, V)]. Every node's judgment is rewritten in place:
    - its variable environment becomes [Γₙ ∪ Γ₁] (stdpp's left-biased
      union: the node's own entries, the enclosing binders' included, take
      precedence; [Γ₁] answers only where [Γₙ] has no entry);
    - its complete-location set becomes [Σₙ ∪ Σ₁];
    - its constraint environment becomes [Cₙ ∪ C₁] (left-biased: the
      entries of the enclosing [letloc]s stay authoritative);
    - its input and output consumable sets become [Uₙ ∪ V] and [Uₙ' ∪ V],
      as do the consumable sets a rule tag carries (T-Let's intermediate
      state, T-LetRegion's body output);
    - nothing else changes: the subject, [Θ], [A], [N], the located type,
      the allocation outputs, every rule tag's other data.
    At the root, with [Γ ⊆ Γ₁], [Σ ⊆ Σ₁], [C ⊆ C₁], that is [Γ₁], [Σ₁],
    [C₁], [U ∪ V] (lem:weaken-gs's and lem:weaken-c's supersets as
    inclusions, not overridings).

    The hypotheses ([WI]), read at the root:
    - avoidance (def:avoids, [Avd], [AvdE]): every entry [Γ₁] or [C₁] adds
      (a key the root does not have) and every member [Σ₁] adds avoids the
      subject — no atom or region it names, keys and values both, the bare
      region of a [start] form included, is bound by a [letloc], a
      [letregion] or a clause annotation of the subject; every member of
      [V] avoids it;
    - [V] meets none of the subject's consumed locations ([consumed],
      def:consumed-locations);
    - lem:weaken-c's restrictions 2 and 3 at every node, each read at that
      node's own constraint environment ([CRootOK], [NodeCOK]): no added
      [advanceField] entry at a T-DataConstructor or T-App destination, at a
      non-root position of a T-App output family, or at a chain root a
      T-LetLoc-Advance-Tags node reads; no added entry whose predecessor is
      a non-root position of a T-App output family.

    lem:weaken-gs's side condition (no added complete location pending) is
    not needed ([lem_weaken_gs] keeps it as the source states it;
    [lem_weaken_gs_strong] drops it), as in Lean. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Results.Layout Syntax Results.Syntax Names Results.Names Envs
  Results.Envs Traversal Deriv Results.Deriv Chains Results.Chains Typing Results.Typing Coherent Results.Coherent Rename Results.Rename Flow Results.Flow
  Results.OutputAtoms Traces Results.AllocDomain.

(** ** Avoidance (def:avoids) *)

(** No name of the location is among the binder names [bs]. *)
Definition Avd (l : Loc) (bs : list Name) : Prop := ∀ n, n ∈ loc_names l → n ∉ bs.

(** A constraint entry avoids: its key and every name of its value (the
    locations it names and the bare region of a [start]). *)
Definition AvdE (k : Loc) (le : LocExpr) (bs : list Name) : Prop := Avd k bs ∧ ∀ n, n ∈ locexpr_names le → n ∉ bs.

(** ** The transform *)

Record Wk := MkWk { wk_G : TEnv; wk_S : LocSet; wk_C : CEnv; wk_V : LocSet }.

Definition wk_ty (w : Wk) (G : TyCtx) : TyCtx := MkTyCtx (tc_G G ∪ wk_G w) (tc_S G ∪ wk_S w) (tc_C G ∪ wk_C w).
Definition wk_al (w : Wk) (Ω : AlCtx) : AlCtx := MkAlCtx (ac_A Ω) (ac_N Ω) (ac_U Ω ∪ wk_V w).

Definition wk_judg (w : Wk) (J : Judg) : Judg :=
  match J with
  | JExp (MkEJ Θ G Ω e t Ω') => JExp (MkEJ Θ (wk_ty w G) (wk_al w Ω) e t (wk_al w Ω'))
  | JPat (MkPJ Θ s G Ω p t Ω') => JPat (MkPJ Θ s (wk_ty w G) (wk_al w Ω) p t (wk_al w Ω'))
  | _ => J
  end.

Definition wk_rule (w : Wk) (r : TRule) : TRule :=
  match r with
  | RLet mid => RLet (wk_al w mid)
  | RLetRegion A2 U2 => RLetRegion A2 (U2 ∪ wk_V w)
  | r => r
  end.

Definition wk_lab (w : Wk) (lab : TLabel) : TLabel := MkTLabel (wk_rule w (lrule lab)) (wk_judg w (lconcl lab)).

Definition wk_tree (w : Wk) (t : rtree TLabel) : rtree TLabel := tmap (wk_lab w) t.

Lemma wk_tree_node w lab ks : wk_tree w (RNode lab ks) = RNode (wk_lab w lab) (wk_tree w <$> ks).
Proof. done. Qed.

Lemma tconcl_wk w t : tconcl (wk_tree w t) = wk_judg w (tconcl t).
Proof. by destruct t. Qed.

(** ** Consumed locations (def:consumed-locations) *)

(** A T-DataConstructor node's own subtracted set [K_J]: the factored field
    locations [L^{ρ.(K,j)}], [1 ≤ j ≤ m], and the chain locations [L'_t^ρ];
    exactly what [Rule_Data]'s output clause removes from [U]. *)
Definition node_consumed (lab : TLabel) : LocSet :=
  match lrule lab, lconcl lab with
  | RData τs Ls Ls', JExp (MkEJ _ _ _ (EData K l _) t _) =>
      list_to_set ((λ jj, MkLoc (loc_atom l) (pos_extend (loc_pos l) [MkKey K jj])) <$> seq 1 (num_factored τs (lty_ty t))) ∪
      list_to_set ((λ a, MkLoc a (loc_pos l)) <$> Ls')
  | _, _ => ∅
  end.

Fixpoint consumed (t : rtree TLabel) : LocSet :=
  match t with RNode lab ks => node_consumed lab ∪ union_list (List.map consumed ks) end.

(** ** lem:weaken-c's restrictions 2 and 3, at a node's own [C] *)

(** No entry [C₁] adds at [k] (relative to [C]) is an [advanceField]. *)
Definition NoAdv (C1 C : CEnv) (k : Loc) : Prop :=
  ∀ le, C1 !! k = Some le → C !! k = None → ∀ l' K j t, le ≠ LAdvField l' K j t.

(** No entry [C₁] adds (relative to [C]) names [k] as its predecessor. *)
Definition NoPred (C1 C : CEnv) (k : Loc) : Prop :=
  ∀ k' le, C1 !! k' = Some le → C !! k' = None → le_source le ≠ Some k.

Definition NodeCOK (DD : Decls) (C1 : CEnv) (lab : TLabel) : Prop :=
  match lrule lab, lconcl lab with
  | RData _ _ _, JExp (MkEJ _ G _ (EData _ l _) _ _) => NoAdv C1 (tc_C G) l
  | RApp _ _ _, JExp (MkEJ _ G _ (EApp _ _ _) t _) =>
      NoAdv C1 (tc_C G) (lty_loc t) ∧
      ∀ πc, PathOf DD (lty_ty t) πc → πc ≠ [] →
        NoAdv C1 (tc_C G) (MkLoc (loc_atom (lty_loc t)) (pos_extend (loc_pos (lty_loc t)) πc)) ∧
        NoPred C1 (tc_C G) (MkLoc (loc_atom (lty_loc t)) (pos_extend (loc_pos (lty_loc t)) πc))
  | RTags _ L0, JExp (MkEJ _ G _ (ELetLoc l _ _) _ _) => NoAdv C1 (tc_C G) (MkLoc L0 (loc_pos l))
  | _, _ => True
  end.

(** At every node of the tree. *)
Definition CRootOK (DD : Decls) (C1 : CEnv) (t : rtree TLabel) : Prop :=
  ∀ p lab, label_at t p = Some lab → NodeCOK DD C1 lab.

(** ** The avoidance invariant at a node *)

Definition AvdAll (w : Wk) (Γ : TEnv) (Σ : LocSet) (C : CEnv) (bs : list Name) : Prop :=
  (∀ y s, wk_G w !! y = Some s → Γ !! y = None → Avd (lty_loc s) bs) ∧
  (∀ l, l ∈ wk_S w → l ∉ Σ → Avd l bs) ∧
  (∀ k le, wk_C w !! k = Some le → C !! k = None → AvdE k le bs) ∧
  (∀ l, l ∈ wk_V w → Avd l bs).

Definition WIJ (w : Wk) (J : Judg) : Prop :=
  match J with
  | JExp (MkEJ _ (MkTyCtx Γ Σ C) _ e _ _) => AvdAll w Γ Σ C (expr_binders e)
  | JPat (MkPJ _ _ (MkTyCtx Γ Σ C) _ p _ _) => AvdAll w Γ Σ C (pat_binders_names p)
  | _ => False
  end.

Definition WI (DD : Decls) (w : Wk) (t : rtree TLabel) : Prop :=
  WIJ w (tconcl t) ∧ (∀ l, l ∈ wk_V w → l ∉ consumed t) ∧ CRootOK DD (wk_C w) t.

(** ** Small facts *)

Lemma AvdAll_mono w Γ Σ C bs Γ' Σ' C' bs' :
  AvdAll w Γ Σ C bs → (∀ y, Γ' !! y = None → Γ !! y = None) → Σ ⊆ Σ' → (∀ k, C' !! k = None → C !! k = None) →
  (∀ n, n ∈ bs' → n ∈ bs) → AvdAll w Γ' Σ' C' bs'.
Proof.
  intros (H1 & H2 & H3 & H4) HΓ HΣ HC Hbs. split_and!.
  - intros y s Hy Hn n Hl Hb. apply (H1 y s Hy (HΓ y Hn) n Hl). by apply Hbs.
  - intros l Hl Hn n Hm Hb. apply (H2 l Hl ltac:(set_solver) n Hm). by apply Hbs.
  - intros k le Hk Hn. destruct (H3 k le Hk (HC k Hn)) as [Ha Hb]. split.
    + intros n Hm Hb'. apply (Ha n Hm). by apply Hbs.
    + intros n Hm Hb'. apply (Hb n Hm). by apply Hbs.
  - intros l Hl n Hm Hb. apply (H4 l Hl n Hm). by apply Hbs.
Qed.

Lemma bind_vars_union Γ Γ1 bs : bind_vars Γ bs ∪ Γ1 = bind_vars (Γ ∪ Γ1) bs.
Proof.
  unfold bind_vars. revert Γ. induction bs as [|[y s] bs IH]; intros Γ; simpl; [done|]. rewrite IH. by rewrite insert_union_l.
Qed.

Lemma bind_vars_None Γ bs y : bind_vars Γ bs !! y = None → Γ !! y = None.
Proof.
  unfold bind_vars. revert Γ. induction bs as [|[x s] bs IH]; intros Γ H; simpl in *; [done|].
  apply IH in H. by apply lookup_insert_None in H as [? _].
Qed.

Lemma wk_ty_let w Γ Σ C x t1 :
  wk_ty w (MkTyCtx (<[x := t1]> Γ) (Σ ∪ {[lty_loc t1]}) C) =
  MkTyCtx (<[x := t1]> (Γ ∪ wk_G w)) ((Σ ∪ wk_S w) ∪ {[lty_loc t1]}) (C ∪ wk_C w).
Proof. unfold wk_ty. simpl. f_equal; [by rewrite insert_union_l|set_solver]. Qed.

Lemma wk_ty_pat w Γ Σ C bs :
  wk_ty w (MkTyCtx (bind_vars Γ bs) (bind_locs Σ bs) C) =
  MkTyCtx (bind_vars (Γ ∪ wk_G w) bs) (bind_locs (Σ ∪ wk_S w) bs) (C ∪ wk_C w).
Proof. unfold wk_ty, bind_locs. simpl. f_equal; [apply bind_vars_union|set_solver]. Qed.

Lemma wk_ty_loc w Γ Σ C l le :
  wk_ty w (MkTyCtx Γ Σ (<[l := le]> C)) = MkTyCtx (Γ ∪ wk_G w) (Σ ∪ wk_S w) (<[l := le]> (C ∪ wk_C w)).
Proof. unfold wk_ty. simpl. by rewrite insert_union_l. Qed.

Lemma AlCtxEq_wk w O1 O2 : AlCtxEq O1 O2 → AlCtxEq (wk_al w O1) (wk_al w O2).
Proof. intros (HA & HN & HU). unfold wk_al. split_and!; simpl; [done|done|by rewrite HU]. Qed.

(** A transformed premise. *)
Lemma ExpPrem_wk w Θ PG PA PN PU e t PO c (PG' : TyCtx → Prop) (PU' : LocSet → Prop) (PO' : AlCtx → Prop) :
  ExpPrem Θ PG PA PN PU e t PO c →
  (∀ G, PG G → PG' (wk_ty w G)) → (∀ U, PU U → PU' (U ∪ wk_V w)) → (∀ O, PO O → PO' (wk_al w O)) →
  ExpPrem Θ PG' PA PN PU' e t PO' (wk_judg w c).
Proof.
  destruct c as [[Θc Gc [Ac Nc Uc] ec tc Oc]| | |]; simpl; try done.
  intros (-> & HG & HA & HN & HU & -> & -> & HO) H1 H2 H3. split_and!; try done; [by apply H1|by apply H2|by apply H3].
Qed.

Lemma PatPrem_wk w Θ s PG PA PN PU p t PO c (PG' : TyCtx → Prop) (PU' : LocSet → Prop) (PO' : AlCtx → Prop) :
  PatPrem Θ s PG PA PN PU p t PO c →
  (∀ G, PG G → PG' (wk_ty w G)) → (∀ U, PU U → PU' (U ∪ wk_V w)) → (∀ O, PO O → PO' (wk_al w O)) →
  PatPrem Θ s PG' PA PN PU' p t PO' (wk_judg w c).
Proof.
  destruct c as [|[Θc sc Gc [Ac Nc Uc] pc tc Oc]| |]; simpl; try done.
  intros (-> & -> & HG & HA & HN & HU & -> & -> & HO) H1 H2 H3. split_and!; try done; [by apply H1|by apply H2|by apply H3].
Qed.

(** The child's invariant, from the parent's: the child's environments
    extend the parent's keys, its binders are among the parent's. *)
Lemma WIJ_ExpPrem w Θ Γ Σ C PA PN PU e t PO c Γ0 Σ0 C0 bs0 :
  ExpPrem Θ (eq (MkTyCtx Γ Σ C)) PA PN PU e t PO c → AvdAll w Γ0 Σ0 C0 bs0 →
  (∀ y, Γ !! y = None → Γ0 !! y = None) → Σ0 ⊆ Σ → (∀ k, C !! k = None → C0 !! k = None) →
  (∀ n, n ∈ expr_binders e → n ∈ bs0) → WIJ w c.
Proof.
  destruct c as [[Θc Gc [Ac Nc Uc] ec tc Oc]| | |]; simpl; try done.
  intros (-> & <- & _ & _ & _ & -> & -> & _) HA HΓ HΣ HC Hb. by eapply AvdAll_mono.
Qed.

Lemma WIJ_PatPrem w Θ s Γ Σ C PA PN PU p t PO c Γ0 Σ0 C0 bs0 :
  PatPrem Θ s (eq (MkTyCtx Γ Σ C)) PA PN PU p t PO c → AvdAll w Γ0 Σ0 C0 bs0 →
  (∀ y, Γ !! y = None → Γ0 !! y = None) → Σ0 ⊆ Σ → (∀ k, C !! k = None → C0 !! k = None) →
  (∀ n, n ∈ pat_binders_names p → n ∈ bs0) → WIJ w c.
Proof.
  destruct c as [|[Θc sc Gc [Ac Nc Uc] pc tc Oc]| |]; simpl; try done.
  intros (-> & -> & <- & _ & _ & _ & -> & -> & _) HA HΓ HΣ HC Hb. by eapply AvdAll_mono.
Qed.

Lemma consumed_child lab ks k : k ∈ ks → consumed k ⊆ consumed (RNode lab ks).
Proof.
  intros Hk. simpl. apply union_subseteq_r'. clear lab. induction ks as [|k' ks IH]; [set_solver|].
  simpl. apply elem_of_cons in Hk as [->|Hk]; [set_solver|]. specialize (IH Hk). set_solver.
Qed.

Lemma CRootOK_child DD C1 lab ks i k : CRootOK DD C1 (RNode lab ks) → ks !! i = Some k → CRootOK DD C1 k.
Proof. intros H Hk p lab' Hl. apply (H (i :: p) lab'). unfold label_at in *. simpl. by rewrite Hk. Qed.

Lemma CRootOK_root DD C1 lab ks : CRootOK DD C1 (RNode lab ks) → NodeCOK DD C1 lab.
Proof. intros H. by apply (H [] lab). Qed.

Lemma WI_child DD w lab ks i k :
  WI DD w (RNode lab ks) → ks !! i = Some k → WIJ w (tconcl k) → WI DD w k.
Proof.
  intros (_ & HV & HC) Hk HJ. split_and!; [done| |by eapply CRootOK_child].
  intros l Hl Hc. apply (HV l Hl). by apply (consumed_child lab ks k); [eapply elem_of_list_lookup_2|].
Qed.

(** ** Freshness at an enlarged context *)

Lemma FreshCtx_wk w a G Ω :
  FreshCtx a G Ω → (∀ z, a ≠ NVar z) →
  (∀ y s, wk_G w !! y = Some s → tc_G G !! y = None → a ∉ lty_names s) →
  (∀ l, l ∈ wk_S w → l ∉ tc_S G → a ∉ loc_names l) →
  (∀ k le, wk_C w !! k = Some le → tc_C G !! k = None → a ∉ loc_names k ∧ a ∉ locexpr_names le) →
  (∀ l, l ∈ wk_V w → a ∉ loc_names l) →
  FreshCtx a (wk_ty w G) (wk_al w Ω).
Proof.
  destruct G as [Γ Σ C], Ω as [A N U]. intros (H1 & H2 & H3 & H4 & H5 & H6) Hv HG HS HC HV.
  unfold FreshCtx, wk_ty, wk_al. cbn [tc_G tc_S tc_C ac_A ac_N ac_U] in *. split_and!; try done.
  - apply Fresh_tenv_iff. intros x t Hx. split; [apply Hv|]. apply lookup_union_Some_raw in Hx as [Hx|[Hn Hx]].
    + exact (proj2 (proj1 (Fresh_tenv_iff a Γ) H1 x t Hx)).
    + by apply (HG x t).
  - apply Fresh_locset_iff. intros x Hx. apply elem_of_union in Hx as [Hx|Hx].
    + exact (proj1 (Fresh_locset_iff a Σ) H2 x Hx).
    + destruct (decide (x ∈ Σ)) as [Hin|Hout]; [exact (proj1 (Fresh_locset_iff a Σ) H2 x Hin)|by apply HS].
  - apply Fresh_cenv_iff. intros k le Hk. apply lookup_union_Some_raw in Hk as [Hk|[Hn Hk]].
    + exact (proj1 (Fresh_cenv_iff a C) H3 k le Hk).
    + by apply HC.
  - apply Fresh_locset_iff. intros x Hx. apply elem_of_union in Hx as [Hx|Hx].
    + exact (proj1 (Fresh_locset_iff a U) H6 x Hx).
    + by apply HV.
Qed.

(** At a binder name of the node's subject, the invariant gives the
    freshness side conditions above. *)
Lemma FreshCtx_wk_bind w a Γ Σ C Ω bs :
  FreshCtx a (MkTyCtx Γ Σ C) Ω → (∀ z, a ≠ NVar z) → a ∈ bs → AvdAll w Γ Σ C bs →
  FreshCtx a (wk_ty w (MkTyCtx Γ Σ C)) (wk_al w Ω).
Proof.
  intros HF Hv Ha (H1 & H2 & H3 & H4). apply FreshCtx_wk; try done.
  - intros y s Hy Hn Hin. by apply (H1 y s Hy Hn a Hin).
  - intros l Hl Hn Hin. by apply (H2 l Hl Hn a Hin).
  - intros k le Hk Hn. destruct (H3 k le Hk Hn) as [Hk1 Hk2]. split; intros Hin; [by apply (Hk1 a Hin)|by apply (Hk2 a Hin)].
  - intros l Hl Hin. by apply (H4 l Hl a Hin).
Qed.

(** ** Field links, sources and chain roots at an enlarged [C] *)

Lemma InFieldLinks_wk C C1 k : ¬ InFieldLinks C k → NoAdv C1 C k → ¬ InFieldLinks (C ∪ C1) k.
Proof.
  intros H Hn (l' & K & j & t & Hk). apply lookup_union_Some_raw in Hk as [Hk|[Hc Hk]].
  - apply H. by exists l', K, j, t.
  - by apply (Hn _ Hk Hc l' K j t).
Qed.

Lemma InSources_wk C C1 k : ¬ InSources C k → NoPred C1 C k → ¬ InSources (C ∪ C1) k.
Proof.
  intros H Hn (l1 & le & Hl & Hs). apply lookup_union_Some_raw in Hl as [Hl|[Hc Hl]].
  - apply H. by exists l1, le.
  - by apply (Hn _ _ Hl Hc).
Qed.

Lemma ChainRoot_wk C C1 l r : ChainRoot C l r → NoAdv C1 C r → ChainRoot (C ∪ C1) l r.
Proof.
  induction 1 as [l Hl|l l' K k t r Hc Hp _ IH]; intros Hn.
  - apply CR_base. by apply InFieldLinks_wk.
  - eapply CR_step; [|done|by apply IH]. by apply lookup_union_Some_l.
Qed.

Lemma FieldChain_wk DD C C1 l0 K j l' : FieldChain DD C l0 K j l' → FieldChain DD (C ∪ C1) l0 K j l'.
Proof.
  intros (Hj & Hp & Ls & Hlen & H0 & H1 & Hk). split_and!; [done|done|]. exists Ls. split_and!; [done|done|done|].
  intros k Hk1 Hk2. destruct (Hk k Hk1 Hk2) as (ak & ak1 & τk & Ha & Ha1 & Hτ & Hc). exists ak, ak1, τk.
  split_and!; [done|done|done|]. by apply lookup_union_Some_l.
Qed.

(** ** Validity *)

Lemma notK_of_consumed (lab : TLabel) τs Ls Ls' Θ G Ω K l args t Ω' x :
  lab = MkTLabel (RData τs Ls Ls') (JExp (MkEJ Θ G Ω (EData K l args) t Ω')) →
  x ∉ node_consumed lab →
  (∀ jj, 1 ≤ jj → jj ≤ num_factored τs (lty_ty t) → x ≠ MkLoc (loc_atom l) (pos_extend (loc_pos l) [MkKey K jj])) ∧
  (∀ a, a ∈ Ls' → x ≠ MkLoc a (loc_pos l)).
Proof.
  intros -> Hx. unfold node_consumed in Hx. simpl in Hx. split.
  - intros jj H1 H2 ->. apply Hx. apply elem_of_union_l, elem_of_list_to_set, elem_of_list_fmap. exists jj.
    split; [done|]. apply elem_of_seq. lia.
  - intros a Ha ->. apply Hx. apply elem_of_union_r, elem_of_list_to_set, elem_of_list_fmap. by exists a.
Qed.

Lemma loc_names_region l : NRegion (pos_region (loc_pos l)) ∈ loc_names l.
Proof. destruct l as [a [R π]]. unfold loc_names, pos_names. simpl. set_solver. Qed.

Section valid.
  Context (DD : Decls) (FD : list FunDecl) (w : Wk).

  Theorem TValid_wk t : TValid DD FD t → WI DD w t → TValid DD FD (wk_tree w t).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv HI.
    assert (IHk : ∀ i k, ks !! i = Some k → TValid DD FD k → WI DD w k → TValid DD FD (wk_tree w k)).
    { intros i k Hk. rewrite Forall_forall in IH. apply IH. by eapply elem_of_list_lookup_2. }
    pose proof HI as (HJ & HV & HC). pose proof (CRootOK_root _ _ _ _ HC) as HN.
    rewrite wk_tree_node.
    destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - (* T-Var *)
      destruct j as [Θ [Γ Σ C] Ω e t Ω']. apply adequacy_Var in Hv as [Hr ->].
      destruct e as [[z|l]| | | | | |]; try done. destruct Hr as (Hz & HS & HT & HΩ).
      unfold wk_lab. cbn [wk_rule wk_judg lrule lconcl]. apply adequacy_Var. split; [|done]. simpl.
      split_and!; [by apply lookup_union_Some_l|set_solver|done|by apply AlCtxEq_wk].
    - (* T-Concrete-Loc *)
      destruct j as [Θ [Γ Σ C] Ω e t Ω']. apply adequacy_ConcLoc in Hv as [Hr ->].
      destruct e as [[z|l]| | | | | |]; try done. destruct Hr as (Hl & HS & HT & HΩ).
      unfold wk_lab. cbn [wk_rule wk_judg lrule lconcl]. apply adequacy_ConcLoc. split; [|done]. simpl.
      split_and!; [done|set_solver|done|by apply AlCtxEq_wk].
    - (* T-App *)
      destruct Hs as (ts & xs & ef & Θ & [Γ Σ C] & [A N U] & fn & locs & args & t & [A' N' U'] & ->).
      apply adequacy_App in Hv as (Hr & Hlen & Hks). simpl in HJ, HN. destruct HN as [HN1 HN2].
      unfold wk_lab. cbn [wk_rule wk_judg lrule lconcl wk_ty wk_al tc_G tc_S tc_C ac_A ac_N ac_U].
      apply adequacy_App. split_and!.
      + simpl in Hr |- *. destruct Hr as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15).
        split_and!; try done.
        * by apply InFieldLinks_wk.
        * intros πc Hp Hne. destruct (R12 πc Hp Hne) as (Q1 & Q2 & Q3). destruct (HN2 πc Hp Hne) as [P1 P2].
          split_and!; [by apply InFieldLinks_wk|by apply InSources_wk|done].
        * rewrite R15. set_solver.
      + by rewrite length_fmap.
      + intros i v k Hvi Hk. rewrite list_lookup_fmap in Hk. destruct (ks !! i) as [k0|] eqn:Hk0; [|done].
        injection Hk as <-. destruct (Hks i v k0 Hvi Hk0) as (Hv0 & a & l' & Ha & Hl' & Hp). split.
        * apply (IHk i k0 Hk0 Hv0). eapply (WI_child DD w _ ks i); [exact HI|done|].
          eapply WIJ_ExpPrem; [exact Hp|exact HJ|done|done|done|]. intros n Hn. by apply elem_of_nil in Hn.
        * exists a, l'. split_and!; [done|done|]. rewrite tconcl_wk.
          eapply ExpPrem_wk; [exact Hp|intros G <-; reflexivity|intros U0 <-; reflexivity|apply AlCtxEq_wk].
    - (* T-DataConstructor *)
      destruct Hs as (τs & Ls & Ls' & Θ & [Γ Σ C] & [A N U] & K & l & args & t & [A' N' U'] & ->).
      apply adequacy_Data in Hv as (Hr & Hlen & Hks). pose proof HJ as HJ'. simpl in HJ, HN.
      unfold wk_lab. cbn [wk_rule wk_judg lrule lconcl wk_ty wk_al tc_G tc_S tc_C ac_A ac_N ac_U].
      assert (HVK : ∀ x, x ∈ wk_V w →
        (∀ jj, 1 ≤ jj → jj ≤ num_factored τs (lty_ty t) → x ≠ MkLoc (loc_atom l) (pos_extend (loc_pos l) [MkKey K jj])) ∧
        (∀ a, a ∈ Ls' → x ≠ MkLoc a (loc_pos l))).
      { intros x Hx. eapply notK_of_consumed; [reflexivity|]. intros Hin. apply (HV x Hx). simpl. by apply elem_of_union_l. }
      apply adequacy_Data. split_and!.
      + simpl in Hr |- *.
        destruct Hr as (D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & D11 & D12 & D13 & D14 & D15 & D16 & D17 & D18 & D19 & D20).
        split_and!; try done.
        * intros jj H1 H2. destruct (D7 jj H1 H2) as (aj & aj1 & τj & ? & ? & ? & HC'). exists aj, aj1, τj.
          split_and!; try done. by apply lookup_union_Some_l.
        * intros Hp. destruct (D8 Hp) as (a0 & am & ? & ? & HC'). exists a0, am. split_and!; try done.
          by apply lookup_union_Some_l.
        * intros k H1 H2. destruct (D9 k H1 H2) as (ak & ak1 & ? & ? & HC'). exists ak, ak1. split_and!; try done.
          by apply lookup_union_Some_l.
        * by apply InFieldLinks_wk.
        * intros jj H1 H2. apply elem_of_union_l. by apply D16.
        * intros tt a Ha. apply elem_of_union_l. by apply (D17 tt a).
        * intros x. rewrite elem_of_union. split.
          -- intros [Hx|Hx].
             ++ apply D20 in Hx as [[Hx1 Hx2]|Hx]; [left; split; [set_solver|done]|by right].
             ++ left. split; [set_solver|by apply HVK].
          -- intros [[Hx1 Hx2]|Hx].
             ++ apply elem_of_union in Hx1 as [Hx1|Hx1]; [left; apply D20; left; by split|by right].
             ++ left. apply D20. by right.
      + by rewrite length_fmap.
      + intros i v k Hvi Hk. rewrite list_lookup_fmap in Hk. destruct (ks !! i) as [k0|] eqn:Hk0; [|done].
        injection Hk as <-. destruct (Hks i v k0 Hvi Hk0) as (Hv0 & H1 & H2).
        assert (HWk : ∀ PG PA PN PU tt PO, ExpPrem Θ PG PA PN PU (EVal v) tt PO (tconcl k0) →
                  PG = eq (MkTyCtx Γ Σ C) → WI DD w k0).
        { intros PG PA PN PU tt PO Hp ->. eapply (WI_child DD w _ ks i); [exact HI|done|].
          eapply WIJ_ExpPrem; [exact Hp|exact HJ|done|done|done|]. intros n Hn. by apply elem_of_nil in Hn. }
        split_and!.
        * apply (IHk i k0 Hk0 Hv0). destruct (decide (i < num_factored τs (lty_ty t))) as [Hi|Hi].
          -- destruct (H1 Hi) as (τj & _ & Hp). by eapply HWk.
          -- destruct (H2 ltac:(lia)) as (a & _ & Hp). by eapply HWk.
        * intros Hi. destruct (H1 Hi) as (τj & Hτ & Hp). exists τj. split; [done|]. rewrite tconcl_wk.
          eapply ExpPrem_wk; [exact Hp|intros G <-; reflexivity|intros U0 <-; reflexivity|apply AlCtxEq_wk].
        * intros Hi. destruct (H2 Hi) as (a & Ha & Hp). exists a. split; [done|]. rewrite tconcl_wk.
          eapply ExpPrem_wk; [exact Hp|intros G <-; reflexivity|intros U0 <-; reflexivity|apply AlCtxEq_wk].
    - (* T-Let *)
      destruct Hs as (mid & Θ & Γ & Σ & C & Ω & x & t1 & e1 & e2 & t & Ω' & ->).
      apply adequacy_Let in Hv as (k0 & k1 & -> & Hv0 & Hv1 & H0 & H1). simpl in HJ.
      unfold wk_lab. cbn [wk_rule wk_judg lrule lconcl wk_ty wk_al tc_G tc_S tc_C].
      apply adequacy_Let. exists (wk_tree w k0), (wk_tree w k1). split_and!.
      + done.
      + apply (IHk 0 k0 eq_refl Hv0). eapply (WI_child DD w _ _ 0); [exact HI|done|].
        eapply WIJ_ExpPrem; [exact H0|exact HJ|done|done|done|]. intros n Hn. simpl. set_solver.
      + apply (IHk 1 k1 eq_refl Hv1). eapply (WI_child DD w _ _ 1); [exact HI|done|].
        eapply WIJ_ExpPrem; [exact H1|exact HJ| |set_solver|done|].
        * intros y Hy. by apply lookup_insert_None in Hy as [? _].
        * intros n Hn. simpl. set_solver.
      + rewrite tconcl_wk. eapply ExpPrem_wk; [exact H0|intros G <-; reflexivity|intros U0 <-; reflexivity|apply AlCtxEq_wk].
      + rewrite tconcl_wk. eapply ExpPrem_wk; [exact H1|intros G <-; symmetry; apply wk_ty_let|intros U0 <-; reflexivity|apply AlCtxEq_wk].
    - (* T-Pattern *)
      destruct Hs as (Θ & s0 & Γ & Σ & C & Ω & K & bs & e & t & Ω' & ->).
      apply adequacy_Pattern in Hv as (Hr & k & -> & Hvk & Hp). simpl in HJ.
      unfold wk_lab. cbn [wk_rule wk_judg lrule lconcl wk_ty wk_al tc_G tc_S tc_C].
      apply adequacy_Pattern. split.
      + destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6). split_and!; try done.
        intros i b Hb. change (MkTyCtx (Γ ∪ wk_G w) (Σ ∪ wk_S w) (C ∪ wk_C w)) with (wk_ty w (MkTyCtx Γ Σ C)).
        eapply FreshCtx_wk_bind; [exact (H2 i b Hb)|intros z [=]| |exact HJ].
        apply elem_of_app. left. apply elem_of_mjoin_fmap. exists b. split; [by eapply elem_of_list_lookup_2|].
        by right; left.
      + exists (wk_tree w k). split_and!; [done| |].
        * apply (IHk 0 k eq_refl Hvk). eapply (WI_child DD w _ _ 0); [exact HI|done|].
          eapply WIJ_ExpPrem; [exact Hp|exact HJ| | |done|].
          -- intros y Hy. by apply bind_vars_None in Hy.
          -- unfold bind_locs. set_solver.
          -- intros n Hn. simpl. set_solver.
        * rewrite tconcl_wk. eapply ExpPrem_wk; [exact Hp|intros G <-; symmetry; apply wk_ty_pat|intros U0 <-; reflexivity|apply AlCtxEq_wk].
    - (* T-Case *)
      destruct Hs as (s0 & Θ & [Γ Σ C] & Ω & v & pats & t & Ω' & ->).
      apply adequacy_Case in Hv as (Hr & Hlen & (k0 & Hk0 & Hv0 & Hp0) & Hks). simpl in HJ.
      unfold wk_lab. cbn [wk_rule wk_judg lrule lconcl wk_ty wk_al tc_G tc_S tc_C].
      apply adequacy_Case. split_and!.
      + exact Hr.
      + by rewrite length_fmap.
      + exists (wk_tree w k0). split_and!.
        * by rewrite list_lookup_fmap, Hk0.
        * apply (IHk 0 k0 Hk0 Hv0). eapply (WI_child DD w _ _ 0); [exact HI|done|].
          eapply WIJ_ExpPrem; [exact Hp0|exact HJ|done|done|done|]. intros n Hn. by apply elem_of_nil in Hn.
        * rewrite tconcl_wk. eapply ExpPrem_wk; [exact Hp0|intros G <-; reflexivity|intros U0 <-; reflexivity|apply AlCtxEq_wk].
      + intros i p k Hpi Hk. rewrite list_lookup_fmap in Hk. destruct (ks !! S i) as [k1|] eqn:Hk1; [|done].
        injection Hk as <-. destruct (Hks i p k1 Hpi Hk1) as (Hv1 & Hp1). split.
        * apply (IHk _ k1 Hk1 Hv1). eapply (WI_child DD w _ ks (S i)); [exact HI|exact Hk1|].
          eapply WIJ_PatPrem; [exact Hp1|exact HJ|done|done|done|]. intros n Hn. simpl.
          apply elem_of_list_join. exists (pat_binders_names p). split; [done|].
          apply elem_of_list_In, in_map_iff. exists p. split; [done|]. apply elem_of_list_In. by eapply elem_of_list_lookup_2.
        * rewrite tconcl_wk. eapply PatPrem_wk; [exact Hp1|intros G <-; reflexivity|intros U0 <-; reflexivity|apply AlCtxEq_wk].
    - (* T-LetLoc-Start *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & R & τ & e & t & Ω' & ->).
      apply adequacy_Start in Hv as (Hr & k & -> & Hvk & Hp). simpl in HJ.
      unfold wk_lab. cbn [wk_rule wk_judg lrule lconcl wk_ty wk_al tc_G tc_S tc_C ac_A ac_N ac_U].
      apply adequacy_Start. split.
      + destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6). split_and!; try done.
        change (MkTyCtx (Γ ∪ wk_G w) (Σ ∪ wk_S w) (C ∪ wk_C w)) with (wk_ty w (MkTyCtx Γ Σ C)).
        change (MkAlCtx A N (U ∪ wk_V w)) with (wk_al w (MkAlCtx A N U)).
        eapply FreshCtx_wk_bind; [exact H4|intros z [=]|by left|exact HJ].
      + exists (wk_tree w k). split_and!; [done| |].
        * apply (IHk 0 k eq_refl Hvk). eapply (WI_child DD w _ _ 0); [exact HI|done|].
          eapply WIJ_ExpPrem; [exact Hp|exact HJ|done|done| |].
          -- intros y Hy. by apply lookup_insert_None in Hy as [? _].
          -- intros n Hn. simpl. set_solver.
        * rewrite tconcl_wk. eapply ExpPrem_wk; [exact Hp|intros G <-; symmetry; apply wk_ty_loc|intros U0 <-; reflexivity|apply AlCtxEq_wk].
    - (* T-LetLoc-Advance-Tags *)
      destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l & l' & K & e & t & Ω' & ->).
      apply adequacy_Tags in Hv as (Hr & k & -> & Hvk & Hp). simpl in HJ, HN.
      unfold wk_lab. cbn [wk_rule wk_judg lrule lconcl wk_ty wk_al tc_G tc_S tc_C ac_A ac_N ac_U].
      apply adequacy_Tags. split.
      + simpl. destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9). split_and!; try done.
        * destruct H4 as (τρ & Q1 & Q2 & Q3 & Q4). exists τρ. split_and!; try done. by apply FieldChain_wk.
        * by apply ChainRoot_wk.
        * change (MkTyCtx (Γ ∪ wk_G w) (Σ ∪ wk_S w) (C ∪ wk_C w)) with (wk_ty w (MkTyCtx Γ Σ C)).
          change (MkAlCtx A N (U ∪ wk_V w)) with (wk_al w (MkAlCtx A N U)).
          eapply FreshCtx_wk_bind; [exact H7|intros z [=]|by left|exact HJ].
      + exists (wk_tree w k). split_and!; [done| |].
        * apply (IHk 0 k eq_refl Hvk). eapply (WI_child DD w _ _ 0); [exact HI|done|].
          eapply WIJ_ExpPrem; [exact Hp|exact HJ|done|done| |].
          -- intros y Hy. by apply lookup_insert_None in Hy as [? _].
          -- intros n Hn. simpl. set_solver.
        * rewrite tconcl_wk. eapply ExpPrem_wk; [exact Hp|intros G <-; symmetry; apply wk_ty_loc|intros U0 <-; reflexivity|apply AlCtxEq_wk].
    - (* T-LetLoc-Advance-Field *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & l' & K & jj & t0 & e & t & Ω' & ->).
      apply adequacy_Field in Hv as (Hr & k & -> & Hvk & Hp). simpl in HJ.
      unfold wk_lab. cbn [wk_rule wk_judg lrule lconcl wk_ty wk_al tc_G tc_S tc_C ac_A ac_N ac_U].
      apply adequacy_Field. split.
      + simpl. destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11). split_and!; try done.
        * set_solver.
        * set_solver.
        * by apply FieldChain_wk.
        * change (MkTyCtx (Γ ∪ wk_G w) (Σ ∪ wk_S w) (C ∪ wk_C w)) with (wk_ty w (MkTyCtx Γ Σ C)).
          change (MkAlCtx A N (U ∪ wk_V w)) with (wk_al w (MkAlCtx A N U)).
          eapply FreshCtx_wk_bind; [exact H9|intros z [=]|by left|exact HJ].
      + exists (wk_tree w k). split_and!; [done| |].
        * apply (IHk 0 k eq_refl Hvk). eapply (WI_child DD w _ _ 0); [exact HI|done|].
          eapply WIJ_ExpPrem; [exact Hp|exact HJ|done|done| |].
          -- intros y Hy. by apply lookup_insert_None in Hy as [? _].
          -- intros n Hn. simpl. set_solver.
        * rewrite tconcl_wk. eapply ExpPrem_wk; [exact Hp|intros G <-; symmetry; apply wk_ty_loc|intros U0 <-; reflexivity|apply AlCtxEq_wk].
    - (* T-LetLoc-After *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & t' & e & t & Ω' & ->).
      apply adequacy_After in Hv as (Hr & k & -> & Hvk & Hp). simpl in HJ.
      unfold wk_lab. cbn [wk_rule wk_judg lrule lconcl wk_ty wk_al tc_G tc_S tc_C ac_A ac_N ac_U].
      apply adequacy_After. split.
      + simpl. destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11). split_and!; try done.
        * set_solver.
        * set_solver.
        * change (MkTyCtx (Γ ∪ wk_G w) (Σ ∪ wk_S w) (C ∪ wk_C w)) with (wk_ty w (MkTyCtx Γ Σ C)).
          change (MkAlCtx A N (U ∪ wk_V w)) with (wk_al w (MkAlCtx A N U)).
          eapply FreshCtx_wk_bind; [exact H9|intros z [=]|by left|exact HJ].
      + exists (wk_tree w k). split_and!; [done| |].
        * apply (IHk 0 k eq_refl Hvk). eapply (WI_child DD w _ _ 0); [exact HI|done|].
          eapply WIJ_ExpPrem; [exact Hp|exact HJ|done|done| |].
          -- intros y Hy. by apply lookup_insert_None in Hy as [? _].
          -- intros n Hn. simpl. set_solver.
        * rewrite tconcl_wk. eapply ExpPrem_wk; [exact Hp|intros G <-; symmetry; apply wk_ty_loc|intros U0 <-; reflexivity|apply AlCtxEq_wk].
    - (* T-LetRegion *)
      destruct Hs as (A2 & U2 & Θ & [Γ Σ C] & A & N & U & R & τa & e & t & [A' N' U'] & ->).
      apply adequacy_LetRegion in Hv as (Hr & k & -> & Hvk & Hp). simpl in HJ.
      assert (HVR : ∀ x, x ∈ wk_V w → pos_region (loc_pos x) ≠ R).
      { intros x Hx HR. destruct HJ as (_ & _ & _ & H4). apply (H4 x Hx (NRegion (pos_region (loc_pos x))));
          [apply loc_names_region|rewrite HR; by left]. }
      unfold wk_lab. cbn [wk_rule wk_judg lrule lconcl wk_ty wk_al tc_G tc_S tc_C ac_A ac_N ac_U].
      apply adequacy_LetRegion. split.
      + simpl. destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6 & H7). split_and!; try done.
        * change (MkTyCtx (Γ ∪ wk_G w) (Σ ∪ wk_S w) (C ∪ wk_C w)) with (wk_ty w (MkTyCtx Γ Σ C)).
          change (MkAlCtx A N (U ∪ wk_V w)) with (wk_al w (MkAlCtx A N U)).
          eapply FreshCtx_wk_bind; [exact H2|intros z [=]|by left|exact HJ].
        * intros x Hx HxR. apply elem_of_union in Hx as [Hx|Hx]; [by apply H5|by destruct (HVR x Hx)].
        * rewrite H7. apply set_eq. intros x. rewrite elem_of_union, !elem_of_filter, elem_of_union.
          split; [intros [[??]|?]; [tauto|split; [by apply HVR|by right]]|].
          intros [Hx [Hx'|Hx']]; [left; by split|by right].
      + exists (wk_tree w k). split_and!; [done| |].
        * apply (IHk 0 k eq_refl Hvk). eapply (WI_child DD w _ _ 0); [exact HI|done|].
          eapply WIJ_ExpPrem; [exact Hp|exact HJ|done|done|done|]. intros n Hn. simpl. set_solver.
        * rewrite tconcl_wk. eapply ExpPrem_wk; [exact Hp|intros G <-; reflexivity|intros U0 <-; reflexivity|].
          intros O (HO1 & HO2 & HO3). unfold wk_al. simpl. split_and!; [done|done|by rewrite HO3].
    - destruct Hs as (Nb & Θ & fd & ->). done.
    - destruct Hs as (R & L & Θ & P & t & Ω' & ->). done.
  Qed.
End valid.

(** ** Structure *)

Lemma label_at_wk w t p : label_at (wk_tree w t) p = wk_lab w <$> label_at t p.
Proof. apply label_at_tmap. Qed.

Lemma IsNode_wk w t p : IsNode (wk_tree w t) p ↔ IsNode t p.
Proof. apply IsNode_tmap. Qed.

Lemma child_role_wk w lab i : child_role (wk_lab w lab) i = child_role lab i.
Proof. destruct lab as [r J]. unfold child_role, wk_lab. simpl. destruct r; try done. by destruct J as [[]|[]| |]. Qed.

Lemma role_at_wk w t p : role_at (wk_tree w t) p = role_at t p.
Proof.
  unfold role_at. destruct p as [|i p]; [done|]. destruct (last (i :: p)) as [j|]; [|done].
  rewrite label_at_wk. destruct (label_at t _); simpl; [|done]. by rewrite child_role_wk.
Qed.

Lemma case_clauses_wk w lab : case_clauses (wk_lab w lab) = case_clauses lab.
Proof. destruct lab as [r [[Θ G Ω e t Ω']|[]| |]]; destruct r; done. Qed.

Theorem ClauseComplete_wk w t : ClauseComplete t → ClauseComplete (wk_tree w t).
Proof.
  intros Hcc p lab' n Hl Hn. rewrite label_at_wk in Hl. destruct (label_at t p) as [lab|] eqn:E; [|done].
  injection Hl as <-. rewrite case_clauses_wk in Hn. by apply (Hcc p lab).
Qed.

Lemma node_consumed_wk w lab : node_consumed (wk_lab w lab) = node_consumed lab.
Proof. destruct lab as [r [[Θ G Ω e t Ω']|[]| |]]; destruct r; done. Qed.


Lemma rule_name_wk w r : rule_name (wk_rule w r) = rule_name r.
Proof. by destruct r. Qed.

Lemma own_block_wk DD w lab : own_block DD (wk_lab w lab) = own_block DD lab.
Proof. destruct lab as [r [[Θ G Ω e t Ω']|[]| |]]; destruct r; try done; simpl; by destruct e. Qed.

Lemma letregion_of_wk w lab : letregion_of (wk_lab w lab) = letregion_of lab.
Proof. destruct lab as [r [[Θ G Ω e t Ω']|[]| |]]; done. Qed.

Section traces.
  Context (DD : Decls) (w : Wk).

  Theorem IsTrace_wk t tr : IsTrace DD (wk_tree w t) tr ↔ IsTrace DD t tr.
  Proof.
    split.
    - revert tr. induction t as [lab ks IH] using rtree_ind'. intros tr H. rewrite wk_tree_node in H.
      rewrite Forall_forall in IH.
      remember (RNode (wk_lab w lab) (wk_tree w <$> ks)) as u eqn:Hu.
      destruct H as [lab' ks' Hr|lab' k tr0 Hr Hk|lab' k tr0 Hr Hk|lab' k tr0 R Hr HR Hk
        |lab' k0 k1 tr0 tr1 Hr H0 H1|lab' ks' i k tr0 Hr Hi Hki Hk]; injection Hu as -> Hks;
        unfold wk_lab in Hr; cbn [lrule] in Hr; rewrite ?rule_name_wk in Hr.
      + rewrite own_block_wk. by apply IT_leaf.
      + destruct ks as [|k' [|]]; simpl in Hks; try discriminate. injection Hks as ->. rewrite own_block_wk.
        apply IT_prefix; [done|]. apply IH; [by left|done].
      + destruct ks as [|k' [|]]; simpl in Hks; try discriminate. injection Hks as ->. apply IT_pattern; [done|].
        apply IH; [by left|done].
      + destruct ks as [|k' [|]]; simpl in Hks; try discriminate. injection Hks as ->. rewrite letregion_of_wk in HR.
        apply (IT_letregion _ _ _ _ R); [done|done|]. apply IH; [by left|done].
      + destruct ks as [|k0' [|k1' [|]]]; simpl in Hks; try discriminate. injection Hks as -> ->.
        apply IT_let; [done|apply IH; [by left|done]|apply IH; [by right; left|done]].
      + subst ks'. rewrite list_lookup_fmap in Hki. destruct (ks !! i) as [k'|] eqn:E; [|done]. injection Hki as <-.
        apply (IT_case _ _ _ i k'); [done|done|done|]. apply IH; [by eapply elem_of_list_lookup_2|done].
    - induction 1 as [lab ks Hr|lab k tr Hr Hk IH|lab k tr Hr Hk IH|lab k tr R Hr HR Hk IH
        |lab k0 k1 tr0 tr1 Hr H0 IH0 H1 IH1|lab ks i k tr Hr Hi Hki Hk IH]; rewrite wk_tree_node.
      + rewrite <-(own_block_wk DD w). apply IT_leaf. unfold wk_lab. simpl. by rewrite rule_name_wk.
      + rewrite <-(own_block_wk DD w). apply IT_prefix; [|done]. unfold wk_lab. simpl. by rewrite rule_name_wk.
      + apply IT_pattern; [|done]. unfold wk_lab. simpl. by rewrite rule_name_wk.
      + apply (IT_letregion _ _ _ _ R); [unfold wk_lab; simpl; by rewrite rule_name_wk|by rewrite letregion_of_wk|done].
      + apply IT_let; [|done|done]. unfold wk_lab. simpl. by rewrite rule_name_wk.
      + apply (IT_case _ _ _ i (wk_tree w k)); [unfold wk_lab; simpl; by rewrite rule_name_wk|done| |done].
        by rewrite list_lookup_fmap, Hki.
  Qed.

  Lemma W_wk t q : W DD (wk_tree w t) q ↔ W DD t q.
  Proof.
    unfold W. split; intros (tr & H & Hw); exists tr; (split; [|done]);
      [by apply (proj1 (IsTrace_wk t tr))|by apply (proj2 (IsTrace_wk t tr))].
  Qed.

  Lemma map_fmap_l {A B} (g : A → B) (l : list A) : List.map g l = g <$> l.
  Proof. induction l as [|x l IHl]; [done|]. cbn [List.map]. by rewrite IHl. Qed.

  Theorem MustAgree_wk t q : MustAgree DD (wk_tree w t) q ↔ MustAgree DD t q.
  Proof.
    revert q. induction t as [lab ks IH] using rtree_ind'. intros q. rewrite wk_tree_node. rewrite Forall_forall in IH.
    assert (Hm : ∀ i q', (∃ M, List.map (MustAgree DD) (wk_tree w <$> ks) !! i = Some M ∧ M q') ↔
                         (∃ M, List.map (MustAgree DD) ks !! i = Some M ∧ M q')).
    { intros i q'. rewrite !map_fmap_l, !list_lookup_fmap. destruct (ks !! i) as [k|] eqn:E; simpl.
      - split; intros (M & [= <-] & HM); eexists; (split; [done|]);
          [apply (IH k (elem_of_list_lookup_2 _ _ _ E))|apply (IH k (elem_of_list_lookup_2 _ _ _ E))]; done.
      - split; by intros (M & [=] & _). }
    assert (HW : ∀ i, (∃ k0, (wk_tree w <$> ks) !! i = Some k0 ∧ ¬ W DD k0 q) ↔ (∃ k0, ks !! i = Some k0 ∧ ¬ W DD k0 q)).
    { intros i. rewrite list_lookup_fmap. destruct (ks !! i) as [k|]; simpl.
      - split.
        + intros (k0 & [= <-] & Hn). exists k. split; [done|]. by rewrite W_wk in Hn.
        + intros (k0 & [= <-] & Hn). exists (wk_tree w k). split; [done|]. by rewrite W_wk.
      - split; by intros (k0 & [=] & _). }
    assert (Hasym : Asym DD (wk_tree w <$> ks) q ↔ Asym DD ks q).
    { unfold Asym. setoid_rewrite list_lookup_fmap.
      split; intros [(i & k & Hi & Hk & Hw) Hn].
      - destruct (ks !! i) as [k'|] eqn:E; [|done]. injection Hk as <-. rewrite W_wk in Hw.
        split; [by exists i, k'|]. intros Hall. apply Hn. intros i' k1 Hi' Hk1.
        destruct (ks !! i') as [k1'|] eqn:E1; [|done]. injection Hk1 as <-. rewrite W_wk. by apply (Hall i').
      - split; [exists i, (wk_tree w k); rewrite Hk; by rewrite W_wk|].
        intros Hall. apply Hn. intros i' k1 Hi' Hk1. rewrite <-W_wk. apply (Hall i'); [done|]. by rewrite Hk1. }
    assert (Hcase : (∃ i M, 1 ≤ i ∧ List.map (MustAgree DD) (wk_tree w <$> ks) !! i = Some M ∧ M q) ↔
                    (∃ i M, 1 ≤ i ∧ List.map (MustAgree DD) ks !! i = Some M ∧ M q)).
    { split; intros (i & M & Hi & HM & Hq).
      - destruct (proj1 (Hm i q) (ex_intro _ M (conj HM Hq))) as (M' & ? & ?). by exists i, M'.
      - destruct (proj2 (Hm i q) (ex_intro _ M (conj HM Hq))) as (M' & ? & ?). by exists i, M'. }
    cbn [MustAgree]. unfold wk_lab at 1. cbn [lrule]. rewrite rule_name_wk.
    destruct (rule_name (lrule lab)); try done;
      first [ unfold OwnRead; by rewrite own_block_wk
            | by rewrite !Hm, HW
            | unfold OwnRead, OwnWrite; rewrite !own_block_wk; by rewrite !Hm
            | by rewrite !Hm, letregion_of_wk
            | by rewrite Hcase, Hasym
            | by rewrite !Hm ].
  Qed.
End traces.

(** ** Consumed locations: the source's facts *)

Section consumed.
  Context (DD : Decls) (FD : list FunDecl).

  (** A valid value premise is a T-Var or T-Concrete-Loc leaf: it consumes
      nothing. *)
  Lemma consumed_val k j v : TValid DD FD k → tconcl k = JExp j → ej_e j = EVal v → consumed k = ∅.
  Proof.
    intros Hv Hc He. pose proof (TValid_val_leaf k j v Hv Hc He) as Hk.
    destruct k as [lab ks]. simpl in Hk. subst ks. simpl. rewrite union_empty_r_L.
    unfold tconcl in Hc. simpl in Hc. destruct lab as [r J]. simpl in Hc. subst J.
    unfold node_consumed. simpl. destruct r; try done. destruct j as [Θ G Ω e t Ω']. simpl in He. by subst e.
  Qed.

  Lemma union_list_empty (l : list LocSet) : (∀ X, X ∈ l → X = ∅) → union_list l = ∅.
  Proof. induction l as [|X l IH]; intros H; simpl; [done|]. rewrite (H X ltac:(by left)), IH; [set_solver|]. intros. apply H. by right. Qed.

  (** T-App: its premises are value premises; it consumes nothing. *)
  Lemma consumed_App ts xs ef Θ G Ω fn locs args t Ω' ks :
    TValid DD FD (RNode (MkTLabel (RApp ts xs ef) (JExp (MkEJ Θ G Ω (EApp fn locs args) t Ω'))) ks) →
    consumed (RNode (MkTLabel (RApp ts xs ef) (JExp (MkEJ Θ G Ω (EApp fn locs args) t Ω'))) ks) = ∅.
  Proof.
    intros Hv. pose proof Hv as (Hr & Hlen & Hks)%adequacy_App. cbn [consumed]. replace (node_consumed _) with (∅ : LocSet) by reflexivity. rewrite union_empty_l_L.
    apply union_list_empty. intros X HX. rewrite map_fmap_l in HX. apply elem_of_list_fmap in HX as (k & -> & Hk).
    apply elem_of_list_lookup_1 in Hk as [i Hi].
    destruct (lookup_lt_is_Some_2 args i) as [v Hv0]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
    destruct (Hks i v k Hv0 Hi) as (Hvk & a & l' & _ & _ & Hp). apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & O0 & Hc & _).
    by apply (consumed_val k _ v Hvk Hc).
  Qed.

  (** A T-DataConstructor's own contribution is exactly the set its output
      clause subtracts from [U]. *)
  Lemma node_consumed_Data τs Ls Ls' Θ Γ Σ C A N U K l args t A' N' U' :
    Rule_Data DD τs Ls Ls' (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K l args) t (MkAlCtx A' N' U')) →
    ∀ x, x ∈ U' ↔ (x ∈ U ∧ x ∉ node_consumed (MkTLabel (RData τs Ls Ls')
                     (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K l args) t (MkAlCtx A' N' U'))))) ∨ x = l.
  Proof.
    intros Hr x. simpl in Hr. destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HU).
    rewrite HU. unfold node_consumed. simpl. rewrite elem_of_union, !elem_of_list_to_set, !elem_of_list_fmap.
    setoid_rewrite elem_of_seq. split.
    - intros [[Hx [H1 H2]]|Hx]; [left|by right]. split; [done|].
      intros [(jj & -> & Hj)|(a & -> & Ha)]; [apply (H1 jj); [lia|lia|done]|by apply (H2 a)].
    - intros [[Hx Hn]|Hx]; [left|by right]. split_and!; [done| |].
      + intros jj H1 H2 ->. apply Hn. left. exists jj. split; [done|lia].
      + intros a Ha ->. apply Hn. right. by exists a.
  Qed.

  (** The union over every constructor occurrence. *)
  Theorem consumed_occurrences t x : x ∈ consumed t ↔ ∃ p lab, label_at t p = Some lab ∧ x ∈ node_consumed lab.
  Proof.
    induction t as [lab ks IH] using rtree_ind'. simpl. rewrite elem_of_union. rewrite Forall_forall in IH. split.
    - intros [Hx|Hx]; [by exists [], lab|].
      apply elem_of_union_list in Hx as (X & HX & Hx). rewrite map_fmap_l in HX.
      apply elem_of_list_fmap in HX as (k & -> & Hk). apply elem_of_list_lookup_1 in Hk as [i Hi].
      destruct (proj1 (IH k (elem_of_list_lookup_2 _ _ _ Hi)) Hx) as (p & lab' & Hl & Hx').
      exists (i :: p), lab'. split; [|done]. unfold label_at in *. simpl. by rewrite Hi.
    - intros ([|i p] & lab' & Hl & Hx); [injection Hl as <-; by left|right].
      unfold label_at in Hl. simpl in Hl. destruct (ks !! i) as [k|] eqn:Hi; [|done]. simpl in Hl.
      apply elem_of_union_list. exists (consumed k). split.
      + rewrite map_fmap_l. apply elem_of_list_fmap. exists k. split; [done|]. by eapply elem_of_list_lookup_2.
      + apply (IH k (elem_of_list_lookup_2 _ _ _ Hi)). exists p, lab'. split; [|done]. unfold label_at. by rewrite Hl.
  Qed.

  (** Containment at every actual subderivation. *)
  Theorem consumed_subtree t p s : subtree_at t p = Some s → consumed s ⊆ consumed t.
  Proof.
    intros Hs x Hx. apply consumed_occurrences in Hx as (q & lab & Hl & Hx). apply consumed_occurrences.
    exists (p ++ q), lab. split; [|done]. unfold label_at in *. rewrite subtree_at_app, Hs. done.
  Qed.
End consumed.

Theorem consumed_wk w t : consumed (wk_tree w t) = consumed t.
Proof.
  apply set_eq. intros x. rewrite !consumed_occurrences. split.
  - intros (p & lab' & Hl & Hx). rewrite label_at_wk in Hl. destruct (label_at t p) as [lab|] eqn:E; [|done].
    injection Hl as <-. rewrite node_consumed_wk in Hx. by exists p, lab.
  - intros (p & lab & Hl & Hx). exists p, (wk_lab w lab). rewrite label_at_wk, Hl. split; [done|].
    by rewrite node_consumed_wk.
Qed.

(** ** A node's constraint keys include the root's *)

Definition JC (J : Judg) : option CEnv :=
  match J with JExp (MkEJ _ G _ _ _ _) => Some (tc_C G) | JPat (MkPJ _ _ G _ _ _ _) => Some (tc_C G) | _ => None end.

Lemma JC_ExpPrem Θ Γ Σ C PA PN PU e t PO c :
  ExpPrem Θ (eq (MkTyCtx Γ Σ C)) PA PN PU e t PO c → JC c = Some C.
Proof. intros (G0 & A0 & N0 & U0 & O0 & -> & <- & _)%ExpPrem_inv. done. Qed.

Lemma JC_PatPrem Θ s Γ Σ C PA PN PU p t PO c :
  PatPrem Θ s (eq (MkTyCtx Γ Σ C)) PA PN PU p t PO c → JC c = Some C.
Proof. intros (G0 & A0 & N0 & U0 & O0 & -> & <- & _)%PatPrem_inv. done. Qed.

Section grows.
  Context (DD : Decls) (FD : list FunDecl).

  Lemma child_cenv lab ks i k C :
    TValid DD FD (RNode lab ks) → JC (lconcl lab) = Some C → ks !! i = Some k →
    ∃ Ck, JC (tconcl k) = Some Ck ∧ ∀ key, Ck !! key = None → C !! key = None.
  Proof.
    intros Hv HC Hk.
    destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - apply adequacy_Var in Hv as [_ ->]. done.
    - apply adequacy_ConcLoc in Hv as [_ ->]. done.
    - destruct Hs as (ts & xs & ef & Θ & [Γ Σ C0] & Ω & fn & locs & args & t & Ω' & ->). simpl in HC. injection HC as <-.
      apply adequacy_App in Hv as (_ & Hlen & Hks). destruct (lookup_lt_is_Some_2 args i) as [v Hv]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
      destruct (Hks i v k Hv Hk) as (_ & a & l' & _ & _ & Hp). exists C0. split; [by eapply JC_ExpPrem|done].
    - destruct Hs as (τs & Ls & Ls' & Θ & [Γ Σ C0] & Ω & K & l & args & t & Ω' & ->). simpl in HC. injection HC as <-.
      apply adequacy_Data in Hv as (_ & Hlen & Hks). destruct (lookup_lt_is_Some_2 args i) as [v Hv]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
      destruct (Hks i v k Hv Hk) as (_ & H1 & H2). exists C0. split; [|done].
      destruct (decide (i < num_factored τs (lty_ty t))) as [Hi|Hi].
      + destruct (H1 Hi) as (? & _ & Hp). by eapply JC_ExpPrem.
      + destruct (H2 ltac:(lia)) as (? & _ & Hp). by eapply JC_ExpPrem.
    - destruct Hs as (mid & Θ & Γ & Σ & C0 & Ω & x & t1 & e1 & e2 & t & Ω' & ->). simpl in HC. injection HC as <-.
      apply adequacy_Let in Hv as (k0 & k1 & -> & _ & _ & H0 & H1). exists C0. split; [|done].
      destruct i as [|[|i]]; simpl in Hk; injection Hk as <- || done; [by eapply JC_ExpPrem|by eapply JC_ExpPrem].
    - destruct Hs as (Θ & s0 & Γ & Σ & C0 & Ω & K & bs & e & t & Ω' & ->). simpl in HC. injection HC as <-.
      apply adequacy_Pattern in Hv as (_ & k0 & -> & _ & Hp). destruct i as [|i]; simpl in Hk; [|done]. injection Hk as <-.
      exists C0. split; [by eapply JC_ExpPrem|done].
    - destruct Hs as (s0 & Θ & [Γ Σ C0] & Ω & v & pats & t & Ω' & ->). simpl in HC. injection HC as <-.
      apply adequacy_Case in Hv as (_ & Hlen & (k0 & Hk0 & _ & Hp0) & Hks). exists C0. split; [|done].
      destruct i as [|i]; [rewrite Hk0 in Hk; injection Hk as <-; by eapply JC_ExpPrem|].
      destruct (lookup_lt_is_Some_2 pats i) as [p Hp]; [apply lookup_lt_Some in Hk; lia|].
      destruct (Hks i p k Hp Hk) as (_ & Hpp). by eapply JC_PatPrem.
    - destruct Hs as (Θ & Γ & Σ & C0 & A & N & U & l & R & τ & e & t & Ω' & ->). simpl in HC. injection HC as <-.
      apply adequacy_Start in Hv as (_ & k0 & -> & _ & Hp). destruct i as [|i]; simpl in Hk; [|done]. injection Hk as <-.
      eexists. split; [by eapply JC_ExpPrem|]. intros key Hn. by apply lookup_insert_None in Hn as [? _].
    - destruct Hs as (τs & L0 & Θ & Γ & Σ & C0 & A & N & U & l & l' & K & e & t & Ω' & ->). simpl in HC. injection HC as <-.
      apply adequacy_Tags in Hv as (_ & k0 & -> & _ & Hp). destruct i as [|i]; simpl in Hk; [|done]. injection Hk as <-.
      eexists. split; [by eapply JC_ExpPrem|]. intros key Hn. by apply lookup_insert_None in Hn as [? _].
    - destruct Hs as (Θ & Γ & Σ & C0 & A & N & U & l & l' & K & jj & t0 & e & t & Ω' & ->). simpl in HC. injection HC as <-.
      apply adequacy_Field in Hv as (_ & k0 & -> & _ & Hp). destruct i as [|i]; simpl in Hk; [|done]. injection Hk as <-.
      eexists. split; [by eapply JC_ExpPrem|]. intros key Hn. by apply lookup_insert_None in Hn as [? _].
    - destruct Hs as (Θ & Γ & Σ & C0 & A & N & U & l & t' & e & t & Ω' & ->). simpl in HC. injection HC as <-.
      apply adequacy_After in Hv as (_ & k0 & -> & _ & Hp). destruct i as [|i]; simpl in Hk; [|done]. injection Hk as <-.
      eexists. split; [by eapply JC_ExpPrem|]. intros key Hn. by apply lookup_insert_None in Hn as [? _].
    - destruct Hs as (A2 & U2 & Θ & [Γ Σ C0] & A & N & U & R & τa & e & t & Ω' & ->). simpl in HC. injection HC as <-.
      apply adequacy_LetRegion in Hv as (_ & k0 & -> & _ & Hp). destruct i as [|i]; simpl in Hk; [|done]. injection Hk as <-.
      exists C0. split; [by eapply JC_ExpPrem|done].
    - by destruct Hs as (Nb & Θ & fd & ->).
    - by destruct Hs as (R & L & Θ & P & t & Ω' & ->).
  Qed.

  Theorem cenv_grows t p lab C Cn :
    TValid DD FD t → JC (tconcl t) = Some C → label_at t p = Some lab → JC (lconcl lab) = Some Cn →
    ∀ key, Cn !! key = None → C !! key = None.
  Proof.
    revert t C. induction p as [|i p IH]; intros [lab0 ks] C Hv HC Hl HCn key Hn.
    - unfold label_at in Hl. simpl in Hl. injection Hl as Hl. subst lab0. change (JC (lconcl lab) = Some C) in HC.
      rewrite HCn in HC. injection HC as ->. done.
    - unfold label_at in Hl. simpl in Hl. destruct (ks !! i) as [k|] eqn:Hk; [|done]. simpl in Hl.
      destruct (child_cenv lab0 ks i k C Hv HC Hk) as (Ck & HCk & Hsub). apply Hsub.
      apply (IH k Ck); [by eapply TValid_child|done| |done|done]. unfold label_at. by rewrite Hl.
  Qed.
End grows.

(** ** The three source statements *)

(** The combined statement. *)
Theorem weaken_all DD FD w t Θ Γ Σ C Ω e τ Ω' :
  TValid DD FD t → tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω e τ Ω') →
  AvdAll w Γ Σ C (expr_binders e) → (∀ l, l ∈ wk_V w → l ∉ consumed t) → CRootOK DD (wk_C w) t →
  TValid DD FD (wk_tree w t) ∧
  tconcl (wk_tree w t) = JExp (MkEJ Θ (MkTyCtx (Γ ∪ wk_G w) (Σ ∪ wk_S w) (C ∪ wk_C w)) (wk_al w Ω) e τ (wk_al w Ω')) ∧
  (ClauseComplete t → ClauseComplete (wk_tree w t)) ∧ consumed (wk_tree w t) = consumed t ∧
  (∀ p, (IsNode (wk_tree w t) p ↔ IsNode t p) ∧ role_at (wk_tree w t) p = role_at t p) ∧
  (∀ tr, IsTrace DD (wk_tree w t) tr ↔ IsTrace DD t tr) ∧ (∀ q, MustAgree DD (wk_tree w t) q ↔ MustAgree DD t q).
Proof.
  intros Hv Hc HA HV HC. split_and!.
  - apply TValid_wk; [done|]. split_and!; [by rewrite Hc|done|done].
  - by rewrite tconcl_wk, Hc.
  - apply ClauseComplete_wk.
  - apply consumed_wk.
  - intros p. split; [apply IsNode_wk|apply role_at_wk].
  - intros tr. apply IsTrace_wk.
  - intros q. apply MustAgree_wk.
Qed.

Lemma wk_al_empty Ω : wk_al (MkWk ∅ ∅ ∅ ∅) Ω = Ω.
Proof. destruct Ω as [A N U]. unfold wk_al. simpl. by rewrite union_empty_r_L. Qed.

Lemma CRootOK_empty DD t : CRootOK DD ∅ t.
Proof.
  intros p lab _. destruct lab as [r [[Θ G Ω e t' Ω']|[]| |]]; destruct r; simpl; try done; destruct e; try done.
  all: try (intros le Hle; by rewrite lookup_empty in Hle).
  all: try (split; [intros le Hle; by rewrite lookup_empty in Hle|]; intros πc _ _;
            split; [intros le Hle|intros k' le Hle]; by rewrite lookup_empty in Hle).
Qed.

(** lem:weaken-gs, without the source's side condition (not used). *)
Theorem lem_weaken_gs_strong DD FD t Θ Γ Σ C Ω e τ Ω' Γ1 Σ1 :
  TValid DD FD t → tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω e τ Ω') →
  Γ ⊆ Γ1 → Σ ⊆ Σ1 →
  (∀ y s, Γ1 !! y = Some s → Γ !! y = None → Avd (lty_loc s) (expr_binders e)) →
  (∀ l, l ∈ Σ1 → l ∉ Σ → Avd l (expr_binders e)) →
  TValid DD FD (wk_tree (MkWk Γ1 Σ1 ∅ ∅) t) ∧
  tconcl (wk_tree (MkWk Γ1 Σ1 ∅ ∅) t) = JExp (MkEJ Θ (MkTyCtx Γ1 Σ1 C) Ω e τ Ω') ∧
  (ClauseComplete t → ClauseComplete (wk_tree (MkWk Γ1 Σ1 ∅ ∅) t)) ∧ consumed (wk_tree (MkWk Γ1 Σ1 ∅ ∅) t) = consumed t.
Proof.
  intros Hv Hc HΓ HΣ HaΓ HaΣ.
  destruct (weaken_all DD FD (MkWk Γ1 Σ1 ∅ ∅) t Θ Γ Σ C Ω e τ Ω' Hv Hc) as (H1 & H2 & H3 & H4 & _).
  - split_and!; [done|done| |]; simpl.
    + intros k le Hk. by rewrite lookup_empty in Hk.
    + intros l Hl. set_solver.
  - simpl. set_solver.
  - simpl. apply CRootOK_empty.
  - split_and!; try done. rewrite H2. simpl. f_equal. f_equal.
    + f_equal; [by apply map_subseteq_union|set_solver|apply map_union_empty].
    + destruct Ω as [A N U]. unfold wk_al. simpl. by rewrite union_empty_r_L.
    + destruct Ω' as [A N U]. unfold wk_al. simpl. by rewrite union_empty_r_L.
Qed.

(** lem:weaken-gs as the source states it: the added complete locations
    are not pending (a hypothesis the proof does not use). *)
Theorem lem_weaken_gs DD FD t Θ Γ Σ C Ω e τ Ω' Γ1 Σ1 :
  TValid DD FD t → tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω e τ Ω') →
  Γ ⊆ Γ1 → Σ ⊆ Σ1 →
  (∀ y s, Γ1 !! y = Some s → Γ !! y = None → Avd (lty_loc s) (expr_binders e)) →
  (∀ l, l ∈ Σ1 → l ∉ Σ → Avd l (expr_binders e)) →
  (∀ l, l ∈ Σ1 → l ∉ Σ → l ∉ ac_N Ω) →
  TValid DD FD (wk_tree (MkWk Γ1 Σ1 ∅ ∅) t) ∧
  tconcl (wk_tree (MkWk Γ1 Σ1 ∅ ∅) t) = JExp (MkEJ Θ (MkTyCtx Γ1 Σ1 C) Ω e τ Ω').
Proof.
  intros Hv Hc HΓ HΣ HaΓ HaΣ _.
  destruct (lem_weaken_gs_strong DD FD t Θ Γ Σ C Ω e τ Ω' Γ1 Σ1 Hv Hc HΓ HΣ HaΓ HaΣ) as (H1 & H2 & _). done.
Qed.

(** lem:weaken-u. *)
Theorem lem_weaken_u DD FD t Θ G A N U e τ A' N' U' (V : LocSet) :
  TValid DD FD t → tconcl t = JExp (MkEJ Θ G (MkAlCtx A N U) e τ (MkAlCtx A' N' U')) →
  (∀ l, l ∈ V → Avd l (expr_binders e)) → (∀ l, l ∈ V → l ∉ consumed t) →
  TValid DD FD (wk_tree (MkWk ∅ ∅ ∅ V) t) ∧
  tconcl (wk_tree (MkWk ∅ ∅ ∅ V) t) = JExp (MkEJ Θ G (MkAlCtx A N (U ∪ V)) e τ (MkAlCtx A' N' (U' ∪ V))) ∧
  (ClauseComplete t → ClauseComplete (wk_tree (MkWk ∅ ∅ ∅ V) t)) ∧ consumed (wk_tree (MkWk ∅ ∅ ∅ V) t) = consumed t.
Proof.
  intros Hv Hc HaV HV. destruct G as [Γ Σ C].
  destruct (weaken_all DD FD (MkWk ∅ ∅ ∅ V) t Θ Γ Σ C (MkAlCtx A N U) e τ (MkAlCtx A' N' U') Hv Hc) as (H1 & H2 & H3 & H4 & _).
  - unfold AvdAll. simpl. split_and!; try done.
    all: first [intros y s Hy; by rewrite lookup_empty in Hy|intros l Hl; set_solver|intros k le Hk; by rewrite lookup_empty in Hk].
  - done.
  - apply CRootOK_empty.
  - split_and!; try done. rewrite H2. unfold wk_al. simpl. by rewrite !map_union_empty, union_empty_r_L.
Qed.

(** lem:weaken-c, with restrictions 2 and 3 read at each node's own
    constraint environment ([CRootOK]). *)
Theorem lem_weaken_c DD FD t Θ Γ Σ C Ω e τ Ω' C1 :
  TValid DD FD t → tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω e τ Ω') →
  C ⊆ C1 → (∀ k le, C1 !! k = Some le → C !! k = None → AvdE k le (expr_binders e)) → CRootOK DD C1 t →
  TValid DD FD (wk_tree (MkWk ∅ ∅ C1 ∅) t) ∧
  tconcl (wk_tree (MkWk ∅ ∅ C1 ∅) t) = JExp (MkEJ Θ (MkTyCtx Γ Σ C1) Ω e τ Ω') ∧
  (ClauseComplete t → ClauseComplete (wk_tree (MkWk ∅ ∅ C1 ∅) t)) ∧ consumed (wk_tree (MkWk ∅ ∅ C1 ∅) t) = consumed t.
Proof.
  intros Hv Hc HC HaC Hr.
  destruct (weaken_all DD FD (MkWk ∅ ∅ C1 ∅) t Θ Γ Σ C Ω e τ Ω' Hv Hc) as (H1 & H2 & H3 & H4 & _).
  - unfold AvdAll. simpl. split_and!; try done.
    all: first [intros y s Hy; by rewrite lookup_empty in Hy|intros l Hl; set_solver|intros k le Hk; by rewrite lookup_empty in Hk].
  - simpl. set_solver.
  - done.
  - split_and!; try done. rewrite H2. simpl. f_equal. f_equal.
    + f_equal; [apply map_union_empty|set_solver|by apply map_subseteq_union].
    + destruct Ω as [A N U]. unfold wk_al. simpl. by rewrite union_empty_r_L.
    + destruct Ω' as [A N U]. unfold wk_al. simpl. by rewrite union_empty_r_L.
Qed.

(** The source's restrictions 2 and 3 as printed: "added" relative to the
    root's [C], at every node (the chain root read at the node's own
    environment, the [L0] its rule tag carries). Restriction 2's "non-root
    position of such an application's output family" is read at T-App
    alone, as Lean reads it: a T-DataConstructor has no output family in
    the rule's sense, and dropping that reading only weakens the
    hypothesis. *)
Definition NodeCOK_root (DD : Decls) (C1 C : CEnv) (lab : TLabel) : Prop :=
  match lrule lab, lconcl lab with
  | RData _ _ _, JExp (MkEJ _ _ _ (EData _ l _) _ _) => NoAdv C1 C l
  | RApp _ _ _, JExp (MkEJ _ _ _ (EApp _ _ _) t _) =>
      NoAdv C1 C (lty_loc t) ∧
      ∀ πc, PathOf DD (lty_ty t) πc → πc ≠ [] →
        NoAdv C1 C (MkLoc (loc_atom (lty_loc t)) (pos_extend (loc_pos (lty_loc t)) πc)) ∧
        NoPred C1 C (MkLoc (loc_atom (lty_loc t)) (pos_extend (loc_pos (lty_loc t)) πc))
  | RTags _ L0, JExp (MkEJ _ _ _ (ELetLoc l _ _) _ _) => NoAdv C1 C (MkLoc L0 (loc_pos l))
  | _, _ => True
  end.

Lemma NoAdv_mono C1 C C' k : (∀ key, C' !! key = None → C !! key = None) → NoAdv C1 C k → NoAdv C1 C' k.
Proof. intros H Hn le H1 H2. apply (Hn le H1 (H k H2)). Qed.

Lemma NoPred_mono C1 C C' k : (∀ key, C' !! key = None → C !! key = None) → NoPred C1 C k → NoPred C1 C' k.
Proof. intros H Hn k' le H1 H2. apply (Hn k' le H1 (H k' H2)). Qed.

Theorem CRootOK_of_root DD FD t C C1 :
  TValid DD FD t → JC (tconcl t) = Some C →
  (∀ p lab, label_at t p = Some lab → NodeCOK_root DD C1 C lab) → CRootOK DD C1 t.
Proof.
  intros Hv HC H p lab Hl. specialize (H p lab Hl).
  destruct lab as [r [[Θ G Ω e t' Ω']|[]| |]]; destruct r; simpl in *; try done; destruct e; try done.
  all: pose proof (cenv_grows DD FD t p _ C (tc_C G) Hv HC Hl eq_refl) as Hg.
  all: first [ by eapply NoAdv_mono
             | destruct H as [H1 H2]; split; [by eapply NoAdv_mono|]; intros πc Hp Hne;
               destruct (H2 πc Hp Hne) as [H3 H4]; split; [by eapply NoAdv_mono|by eapply NoPred_mono] ].
Qed.

(** lem:weaken-c with the restrictions as the source prints them. *)
Theorem lem_weaken_c_src DD FD t Θ Γ Σ C Ω e τ Ω' C1 :
  TValid DD FD t → tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω e τ Ω') →
  C ⊆ C1 →
  (* 1 *) (∀ k le, C1 !! k = Some le → C !! k = None → AvdE k le (expr_binders e)) →
  (* 2, 3 *) (∀ p lab, label_at t p = Some lab → NodeCOK_root DD C1 C lab) →
  TValid DD FD (wk_tree (MkWk ∅ ∅ C1 ∅) t) ∧
  tconcl (wk_tree (MkWk ∅ ∅ C1 ∅) t) = JExp (MkEJ Θ (MkTyCtx Γ Σ C1) Ω e τ Ω').
Proof.
  intros Hv Hc HC HaC Hr. destruct (lem_weaken_c DD FD t Θ Γ Σ C Ω e τ Ω' C1 Hv Hc HC HaC) as (H1 & H2 & _); [|done].
  eapply CRootOK_of_root; [done| |done]. by rewrite Hc.
Qed.

(** Added entries that are no [advanceField] and name no predecessor (a
    [start] form) meet restrictions 2 and 3 at every node. *)
Lemma CRootOK_inert DD C1 t :
  (∀ k le, C1 !! k = Some le → (∀ l' K j t, le ≠ LAdvField l' K j t) ∧ le_source le = None) → CRootOK DD C1 t.
Proof.
  intros H p lab _. destruct lab as [r [[Θ G Ω e t' Ω']|[]| |]]; destruct r; unfold NodeCOK; simpl; try done; destruct e; simpl; try done.
  all: try (intros le0 Hle _; by apply (proj1 (H _ le0 Hle))).
  all: try (split; [intros le0 Hle _; by apply (proj1 (H _ le0 Hle))|]; intros πc _ _; split;
    [intros le0 Hle _; by apply (proj1 (H _ le0 Hle))|intros k' le0 Hle _; by rewrite (proj2 (H _ le0 Hle))]).
Qed.
