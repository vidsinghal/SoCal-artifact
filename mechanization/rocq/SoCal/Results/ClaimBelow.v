(** * lem:claim-below: cursor bounds for a consumable value below a call output

    The Rocq counterpart of Lean's [lem_claim_below]
    ([Results/ClaimBelow.lean]).

    The proof's local relation (part D): [UC t k e], [C_D(k) = e], an entry
    of the [C] of some judgment of [t]; [UReach t], reachability along its
    successor edges. Under scope discipline [C_D] is a function
    ([UC_functional]): by lem:cenv an entry is the root's or an enclosing
    [letloc]'s, a root entry and a [letloc]'s cannot share a key (the
    [letloc]'s atom is fresh for a [C] containing the root's), and two
    [letloc] entries at one key are one binder's ([letloc_unique], read
    over the whole term, so across sibling clauses too). The relation is
    kept apart from allocation replacement ([AReplaces], def:aenv-replacement)
    and from root-[C] reachability ([RootReach]); [UReach_root] is where
    the two meet, at a free atom.

    - [UC_root_of_free]: an entry of [C_D] keyed at a free atom is the root
      [C]'s.
    - [data_chain_reach]: a T-DataConstructor's destination reaches, along
      its own chain premises, the entry its [A] premise reads.
    - [reach_back] (part D): along a witnessing sequence returned by
      lem:entry-follows ending at a constructor [K]'s input, reachability
      from [K]'s free destination is carried back from each replacement to
      the entry it replaced. The provenance read is each step's own
      producing rule ([EntryStep]); no property of other sequences is read.
    - [RootReach_index_le]: lem:chain-forward along root reachability. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Decide Names Results.Names Rename Envs Results.Envs Resolve Results.Resolve Traversal Results.Traversal
  Results.VWFMeta Deriv Results.Deriv Chains Results.Chains Typing Results.Typing Coherent Results.Coherent Prepare
  Admission Results.Admission Alloc Results.Alloc StoreWF Results.AllocDomain Results.OutputAtoms Flow
  Results.Flow Results.Weaken Results.CEnv Results.Nursery Results.ClaimFlow Results.CallDisjoint
  Results.BinderScope Results.RootAtom Results.ChainDense Results.ClaimDescends Results.ClaimAscent
  Results.NurseryClear Results.EntryFollows Results.ChainForward Results.LivePrefix.

(** ** The union [C_D] and reachability over it *)

Definition UC (t : rtree TLabel) (k : Loc) (e : LocExpr) : Prop :=
  ∃ p C, nodeC t p = Some C ∧ C !! k = Some e.

(** A successor edge of [C_D]: [y], at [x]'s position, has an entry naming [x]. *)
Definition USucc (t : rtree TLabel) (y x : Loc) : Prop := loc_pos y = loc_pos x ∧ ∃ e, UC t y e ∧ le_source e = Some x.

(** [x ⪯_C y]: [y] reached from [x] along successor edges of [C_D]. *)
Definition UReach (t : rtree TLabel) : Loc → Loc → Prop := rtc (λ a b, USucc t b a).

(** Reachability along successor edges of one [C]. *)
Definition RootReach (C : CEnv) : Loc → Loc → Prop := rtc (Pred C).

Lemma Pred_of_source C y x e : C !! y = Some e → le_source e = Some x → loc_pos y = loc_pos x → Pred C x y.
Proof.
  intros Hy Hs Hp. split; [done|]. destruct e as [R τ|l K|[τ l]|l K j t]; simpl in Hs; try done; injection Hs as ->.
  - left. by exists K.
  - right; left. by exists τ.
  - right; right. by exists K, j, t.
Qed.

Lemma Pred_entry C x y : Pred C x y → ∃ e, C !! y = Some e ∧ le_source e = Some x.
Proof. intros (_ & [(K & H)|[(τ & H)|(K & k & t & H)]]); eexists; split; [exact H|done|exact H|done|exact H|done]. Qed.

Lemma RootReach_pos C x y : RootReach C x y → loc_pos x = loc_pos y.
Proof. induction 1 as [|a b c [Hp _] _ IH]; [done|]. by rewrite Hp. Qed.

Section union.
  Context {DD : Decls} {FD : list FunDecl}.
  Context (t : rtree TLabel) (C0 : CEnv) (s : Subj).
  Context (Hv : TValid DD FD t) (HE : ExpClause (tconcl t)) (HJC : JC (tconcl t) = Some C0)
    (Hs : jsubj (tconcl t) = Some s) (Hsc : s_scope s).

  Lemma key_in_names (C : CEnv) k e : C !! k = Some e → NAtom (loc_atom k) ∈ cenv_names C.
  Proof. intros H. apply elem_of_cenv_names. exists k, e. split; [done|]. left. apply elem_of_loc_names. by left. Qed.

  (** [C_D] is a function. *)
  Theorem UC_functional k e1 e2 : UC t k e1 → UC t k e2 → e1 = e2.
  Proof.
    intros (p1 & C1 & HC1 & Hk1) (p2 & C2 & HC2 & Hk2).
    destruct (cenv_decomp (DD := DD) (FD := FD) p1 t C0 C1 Hv HJC HC1 k e1 Hk1) as [R1|(a1 & r1 & lab1 & _ & Hl1 & He1)];
      destruct (cenv_decomp (DD := DD) (FD := FD) p2 t C0 C2 Hv HJC HC2 k e2 Hk2) as [R2|(a2 & r2 & lab2 & _ & Hl2 & He2)].
    - rewrite R1 in R2. by injection R2.
    - exfalso. exact (letloc_not_rootC (DD := DD) (FD := FD) t C0 a2 k e2 Hv HJC (entry_LetlocAt t a2 lab2 k e2 Hl2 He2)
        (key_in_names C0 k e1 R1)).
    - exfalso. exact (letloc_not_rootC (DD := DD) (FD := FD) t C0 a1 k e1 Hv HJC (entry_LetlocAt t a1 lab1 k e1 Hl1 He1)
        (key_in_names C0 k e2 R2)).
    - pose proof (letloc_unique (DD := DD) (FD := FD) a1 t s a2 lab1 lab2 k e1 k e2 Hv HE Hs Hsc Hl1 He1 Hl2 He2 eq_refl)
        as <-.
      rewrite Hl1 in Hl2. injection Hl2 as <-. rewrite He1 in He2. by injection He2.
  Qed.

  (** An entry of [C_D] keyed at a free atom is the root [C]'s. *)
  Lemma UC_root_of_free k e : UC t k e → FreeAtom t (loc_atom k) → C0 !! k = Some e.
  Proof.
    intros (p & C & HC & Hk) Hf.
    destruct (cenv_decomp (DD := DD) (FD := FD) p t C0 C Hv HJC HC k e Hk) as [R|(a & r & lab & _ & Hl & He)]; [done|].
    exfalso. exact (Hf a k e (entry_LetlocAt t a lab k e Hl He) eq_refl).
  Qed.

  (** A [letloc]'s own entry stands in [C_D]. *)
  Lemma UC_of_letloc a lab l le : label_at t a = Some lab → letloc_entry lab = Some (l, le) → UC t l le.
  Proof.
    intros Hl He. unfold label_at in Hl. destruct (subtree_at t a) as [st|] eqn:Hst; [|done]. injection Hl as Hl.
    pose proof (TValid_subtree _ _ _ Hv Hst) as Hvs. destruct st as [lab0 ks]. simpl in Hl. subst lab0.
    destruct (lookup_lt_is_Some_2 ks 0) as [k0 Hk0].
    { rewrite (letloc_one_child (DD := DD) (FD := FD) lab ks _ _ Hvs He). lia. }
    assert (HCs : ∃ Cs, JC (lconcl lab) = Some Cs).
    { unfold letloc_entry in He. destruct (is_letloc_rule (lrule lab)); [|done].
      destruct (lconcl lab) as [[? [] ? ? ? ?]| | |]; try done. by eexists. }
    destruct HCs as (Cs & HCs).
    destruct (cenv_child (DD := DD) (FD := FD) lab ks 0 k0 Cs Hvs HCs Hk0) as [Hc0 _].
    exists (a ++ [0]), (pass_C lab Cs). split.
    - unfold nodeC, label_at. rewrite subtree_at_app, Hst. simpl. rewrite Hk0. simpl. exact Hc0.
    - unfold pass_C. rewrite He. apply lookup_insert.
  Qed.
End union.

Section chains.
  Context {DD : Decls} {FD : list FunDecl}.
  Context (t : rtree TLabel) (Θ : Theta) (G : TyCtx) (Ω : AlCtx) (e : Expr) (τ : LTy) (Ω' : AlCtx).
  Context (Hv : TValid DD FD t) (Hc : tconcl t = JExp (MkEJ Θ G Ω e τ Ω')).

  Lemma cb_JC : JC (tconcl t) = Some (tc_C G).
  Proof. rewrite Hc. by destruct G. Qed.

  Lemma UReach_step x y z : UReach t x y → USucc t z y → UReach t x z.
  Proof. intros H1 H2. eapply rtc_r; [exact H1|exact H2]. Qed.

  (** A T-DataConstructor's destination reaches, along its own chain
      premises, the entry its [A] premise reads at its position. *)
  Lemma data_chain_reach c τs Ls Ls' Θc Γc Σc Cc Ac Nc Uc K d args tc Ac' Nc' Uc' x :
    DataNode DD t c τs Ls Ls' Θc Γc Σc Cc Ac Nc Uc K d args tc Ac' Nc' Uc' →
    ObsAt DD Θc Ac (loc_pos d) (OLoc x) → UReach t d x.
  Proof.
    intros [Hlab Hr] Ho. destruct d as [L ρ]. simpl in Hr, Ho.
    assert (Huc : ∀ k ee, Cc !! k = Some ee → UC t k ee).
    { intros k ee Hk. exists c, Cc. split; [unfold nodeC; by rewrite Hlab|done]. }
    destruct Hr as (_ & _ & _ & _ & HlenLs & HlenLs' & Hfac & Htags & Hafter & _ & _ & _ & _ & Hp1 & Hp0 & _).
    set (m := num_factored τs (lty_ty tc)) in *.
    assert (Hfields : ∀ i, i ≤ m → ∃ a, (L :: Ls) !! i = Some a ∧ UReach t (MkLoc L ρ) (MkLoc a ρ)).
    { induction i as [|i IH]; intros Hi; [exists L; split; [done|apply rtc_refl]|].
      destruct (IH ltac:(lia)) as (a & Ha & Hra).
      destruct (Hfac (S i) ltac:(lia) ltac:(lia)) as (aj & aj1 & τj & Haj & Haj1 & _ & HC).
      simpl in Haj1. rewrite Nat.sub_0_r, Ha in Haj1. injection Haj1 as <-.
      exists aj. split; [done|]. apply (UReach_step _ (MkLoc a ρ)); [done|]. split; [done|].
      eexists. split; [exact (Huc _ _ HC)|done]. }
    destruct (decide (length args - m = 0)) as [Hp|Hp].
    - destruct (Hp0 Hp) as (a & Ha & Hoa & _).
      pose proof (Observe_functional _ _ _ _ _ Ho Hoa) as Hx. injection Hx as ->.
      destruct (Hfields m ltac:(lia)) as (a' & Ha' & Hr'). rewrite Ha in Ha'. by injection Ha' as <-.
    - destruct (Hp1 ltac:(lia)) as (a & Ha & Hoa).
      pose proof (Observe_functional _ _ _ _ _ Ho Hoa) as Hx. injection Hx as ->.
      assert (Hchain : ∀ k, k ≤ length args - m - 1 → ∃ b, Ls' !! k = Some b ∧ UReach t (MkLoc L ρ) (MkLoc b ρ)).
      { induction k as [|k IH]; intros Hk.
        - destruct (Htags ltac:(lia)) as (a0 & am & Ha0 & Ham & HC).
          destruct (Hfields m ltac:(lia)) as (a' & Ha' & Hr'). rewrite Ham in Ha'. injection Ha' as <-.
          exists a0. split; [done|]. apply (UReach_step _ (MkLoc am ρ)); [done|]. split; [done|].
          eexists. split; [exact (Huc _ _ HC)|done].
        - destruct (IH ltac:(lia)) as (b & Hb & Hrb).
          destruct (Hafter (S k) ltac:(lia) ltac:(lia)) as (ak & ak1 & Hak & Hak1 & HC).
          simpl in Hak1. rewrite Nat.sub_0_r, Hb in Hak1. injection Hak1 as <-.
          exists ak. split; [done|]. apply (UReach_step _ (MkLoc b ρ)); [done|]. split; [done|].
          eexists. split; [exact (Huc _ _ HC)|done]. }
      destruct (Hchain (length args - m - 1) ltac:(lia)) as (b & Hb & Hrb).
      replace (length args - m - 1) with (length args - m - 1) in Hb by lia.
      assert (Hpm : length args - m - 1 = length args - m - 1) by done.
      rewrite <-Nat.sub_add_distr in Hb. replace (m + 1) with (S m) in Hb by lia.
      replace (length args - S m) with (length args - m - 1) in Hb by lia.
      rewrite Ha in Hb. by injection Hb as <-.
  Qed.

  (** Part E's backward walk: reachability over [C_D] into a free atom runs
      along root entries only. *)
  Lemma UReach_root x z : UReach t x z → FreeAtom t (loc_atom z) → RootReach (tc_C G) x z.
  Proof.
    intros Hr. revert z Hr.
    refine (rtc_ind_r (λ z, FreeAtom t (loc_atom z) → RootReach (tc_C G) x z) x _ _); [intros; apply rtc_refl|].
    intros a c Hab Hbc IH Hf. rename c into c'. rename a into b. rename c' into c.
    destruct Hbc as (Hpos & e0 & He & Hsrc).
    pose proof (UC_root_of_free t (tc_C G) Hv cb_JC c e0 He Hf) as HR.
    assert (Hfb : FreeAtom t (loc_atom b)).
    { apply (rootC_free t Θ G Ω e τ Ω' Hv Hc).
      apply elem_of_cenv_names. exists c, e0. split; [done|]. right. apply (le_source_loc_names e0 b Hsrc).
      apply elem_of_loc_names. by left. }
    eapply rtc_r; [exact (IH Hfb)|]. exact (Pred_of_source (tc_C G) c b e0 HR Hsrc Hpos).
  Qed.
End chains.

(** lem:chain-forward along root reachability, at every path of the
    position's type, both indices defined. *)
Lemma RootReach_index_le {DD : Decls} {Θ : Theta} St C M x y τ π :
  WriteOnce St → CReal DD Θ St C M → MWF DD Θ M → RootReach C x y →
  TyAt DD Θ (loc_pos x) τ → PathOf DD τ π →
  ∀ cx cy, MRes DD Θ M x cx → MRes DD Θ M y cy →
    ∃ i i', root_at cx π = Some i ∧ root_at cy π = Some i' ∧ i ≤ i'.
Proof.
  intros Hwo Hcr HM Hr HT Hπ. revert y Hr.
  refine (rtc_ind_r (λ y, ∀ cx cy, MRes DD Θ M x cx → MRes DD Θ M y cy →
    ∃ i i', root_at cx π = Some i ∧ root_at cy π = Some i' ∧ i ≤ i') x _ _).
  - intros cx cy Hcx Hcy. set (a := x) in *. rewrite (MRes_functional _ _ _ _ (proj2 HM) Hcy Hcx).
    destruct (MRes_typed M a cx (proj1 HM) Hcx) as (τR & τ1 & HΘ & Ht1 & Hcur).
    destruct HT as (τR' & HΘ' & Ht'). rewrite HΘ in HΘ'. injection HΘ' as <-.
    rewrite (TypeAt_functional _ _ _ _ Ht1 Ht') in Hcur.
    destruct (proj2 (proj_defined_iff _ _ _ Hcur) Hπ) as [cπ Hcπ].
    exists (cur_idx cπ), (cur_idx cπ). split_and!; [by apply root_at_of_proj|by apply root_at_of_proj|done].
  - intros b c Hab Hbc IH cx cy Hcx Hcy. set (a := x) in *.
    destruct (Pred_defined St C M b c Hcr Hbc) as [[cb Hcb] _].
    destruct (IH cx cb Hcx Hcb) as (i & ib & Hi & Hib & Hle1).
    assert (HTb : TyAt DD Θ (loc_pos b) τ) by (by rewrite <-(RootReach_pos C a b Hab)).
    destruct (succ_index_le St C M b c τ π cb cy Hwo Hcr HM Hbc HTb Hπ Hcb Hcy) as (ib' & i' & Hib' & Hi' & Hle2).
    rewrite Hib in Hib'. injection Hib' as <-. exists i, i'. split_and!; [done|done|lia].
Qed.

(** ** Part D: reachability carried back across lem:entry-follows' sequence *)

Section back.
  Context {DD : Decls} {FD : list FunDecl}.
  Context (t : rtree TLabel) (Θ : Theta) (G : TyCtx) (Ω : AlCtx) (e : Expr) (τ : LTy) (Ω' : AlCtx).
  Context (Hv : TValid DD FD t) (Hc : tconcl t = JExp (MkEJ Θ G Ω e τ Ω')) (Hsc : ScopeDisc e).

  Lemma rb_JC : JC (tconcl t) = Some (tc_C G).
  Proof. rewrite Hc. by destruct G. Qed.
  Lemma rb_E : ExpClause (tconcl t). Proof. by rewrite Hc. Qed.
  Lemma rb_s : jsubj (tconcl t) = Some (SExp e). Proof. by rewrite Hc. Qed.

  Context (Ld : Atom) (ρ : Pos) (Hfree : FreeAtom t Ld).

  (** A [letloc] at [ρ] itself: the new entry's one predecessor is the
      old entry. *)
  Lemma back_at p lab y le w :
    label_at t p = Some lab → letloc_entry lab = Some (y, le) → le_source le = Some w →
    UReach t (MkLoc Ld ρ) y → UReach t (MkLoc Ld ρ) w.
  Proof.
    intros Hl He Hsrc Hr. apply rtc_inv_r in Hr as [Heq|(w' & Hw' & _ & e' & He' & Hs')].
    - exfalso. apply (Hfree p y le (entry_LetlocAt t p lab y le Hl He)). by rewrite <-Heq.
    - rewrite (UC_functional t (tc_C G) (SExp e) Hv rb_E rb_JC rb_s Hsc y e' le He'
        (UC_of_letloc t Hv p lab y le Hl He)) in Hs'.
      rewrite Hsrc in Hs'. by injection Hs' as ->.
  Qed.

  (** A [letloc] at a strict prefix: the new entry has no entry of [C_D]
      at [ρ], so nothing reaches it from [L_d^ρ]. *)
  Lemma back_deep p lab lb le y :
    label_at t p = Some lab → letloc_entry lab = Some (lb, le) → loc_atom lb = loc_atom y → loc_pos lb ≠ loc_pos y →
    ¬ UReach t (MkLoc Ld ρ) y.
  Proof.
    intros Hl He Ha Hp Hr. apply rtc_inv_r in Hr as [Heq|(w' & _ & _ & e' & (p2 & C2 & HC2 & Hk2) & _)].
    - apply (Hfree p lb le (entry_LetlocAt t p lab lb le Hl He)). by rewrite Ha, <-Heq.
    - destruct (cenv_decomp (DD := DD) (FD := FD) p2 t (tc_C G) C2 Hv rb_JC HC2 y e' Hk2)
        as [R|(a2 & r2 & lab2 & _ & Hl2 & He2)].
      + apply (letloc_not_rootC (DD := DD) (FD := FD) t (tc_C G) p lb le Hv rb_JC (entry_LetlocAt t p lab lb le Hl He)).
        rewrite Ha. exact (key_in_names (tc_C G) y e' R).
      + pose proof (letloc_unique (DD := DD) (FD := FD) a2 t (SExp e) p lab2 lab y e' lb le Hv rb_E rb_s Hsc Hl2 He2 Hl He
          (eq_sym Ha)) as ->.
        rewrite Hl in Hl2. injection Hl2 as <-. rewrite He in He2. injection He2 as -> _. done.
  Qed.

  (** Part A: no [letloc] binds the atom a T-App names as its output, that
      T-App's [C] being the root's. Scope discipline puts every binder of
      the atom around the T-App, whose [C] then holds the binder's own
      entry (lem:cenv), hence the root [C] does, against the binder's
      freshness (lem:pinned). *)
  Lemma app_out_free pJ labJ ΘJ GJ ΩJ f locs args τl ΩJ' :
    label_at t pJ = Some labJ → lconcl labJ = JExp (MkEJ ΘJ GJ ΩJ (EApp f locs args) τl ΩJ') →
    tc_C GJ = tc_C G → locs !! length args = Some (lty_loc τl) → FreeAtom t (loc_atom (lty_loc τl)).
  Proof.
    intros Hl Hj HC Hloc pB lb le HB Hab.
    destruct (LetlocAt_entry t pB lb le HB) as (labB & HlB & HeB).
    assert (Hown : own_names labJ (NAtom (loc_atom lb))).
    { exists (SExp (EApp f locs args)). split; [by rewrite Hj|]. simpl. right. apply elem_of_list_join.
      exists (loc_names (lty_loc τl)). split; [apply elem_of_loc_names; left; by rewrite Hab|].
      apply elem_of_list_fmap. exists (lty_loc τl). split; [done|]. by eapply elem_of_list_lookup_2. }
    destruct (scope_own (DD := DD) (FD := FD) pB t (SExp e) labB lb le pJ labJ Hv rb_E rb_s Hsc HlB HeB Hl Hown)
      as (r & Hr).
    assert (HnJ : nodeC t pJ = Some (tc_C GJ)) by (unfold nodeC; rewrite Hl; simpl; rewrite Hj; by destruct GJ).
    pose proof (proj2 (lem_cenv (DD := DD) (FD := FD) t pJ (tc_C G) (tc_C GJ) Hv rb_JC HnJ lb le)
      (or_intror (ex_intro _ pB (ex_intro _ r (ex_intro _ labB (conj Hr (conj HlB HeB))))))) as Hk.
    rewrite HC in Hk.
    exact (letloc_not_rootC (DD := DD) (FD := FD) t (tc_C G) pB lb le Hv rb_JC HB (key_in_names _ lb le Hk)).
  Qed.

  (** Part D. *)
  Lemma reach_back c τs Ls Ls' Θc Γc Σc Cc Ac Nc Uc K args tc Ac' Nc' Uc' K0 :
    DataNode DD t c τs Ls Ls' Θc Γc Σc Cc Ac Nc Uc K (MkLoc Ld ρ) args tc Ac' Nc' Uc' →
    ∀ x y, rtc (EntryStep (DD := DD) t K0 (MkBnd c SIn) ρ) x y → UReach t (MkLoc Ld ρ) y → UReach t (MkLoc Ld ρ) x.
  Proof.
    intros HK x y Hseq. revert y Hseq.
    refine (rtc_ind_r (λ y, UReach t (MkLoc Ld ρ) y → UReach t (MkLoc Ld ρ) x) x _ _); [done|].
    intros w y _ Hst IH Hy. apply IH.
    destruct Hst as (Hyp & Hwp & p & lab & v & Hl & Hrep & Hsf & _ & Hg & Hfv).
    assert (HdN : MkLoc Ld ρ ∈ Nc) by (destruct HK as [_ Hr]; simpl in Hr; tauto).
    destruct lab as [r [j| | |]]; unfold RepBy in Hrep; simpl in Hrep; try done.
    destruct j as [Θn Gn Ωn en τn Ωn']; simpl in Hrep, Hsf.
    destruct en as [|f locs vs|K' ld vs|x0 t1 e1 e2|lb le e0|R0 τ0 e0|v0 pats]; destruct r; simpl in Hrep, Hsf;
      try done.
    - (* T-DataConstructor *)
      destruct Hrep as [(Hpd & Had & Hobs)|(Had & Hreg & (π1 & Hπ1 & Hpath) & HD & Hobs)].
      + (* at [ρ]: the destination reaches the entry it read *)
        assert (Hy' : y = ld) by (destruct y, ld; simpl in *; by subst).
        subst y.
        assert (HDN : ∃ Γn Σn Cn An Nn Un An' Nn' Un', DataNode DD t p τs0 Ls0 Ls'0 Θn Γn Σn Cn An Nn Un K' ld vs τn An' Nn' Un'
          ∧ Ωn = MkAlCtx An Nn Un).
        { destruct Gn as [Γn Σn Cn], Ωn as [An Nn Un], Ωn' as [An' Nn' Un'].
          exists Γn, Σn, Cn, An, Nn, Un, An', Nn', Un'. split; [|done]. split; [done|].
          unfold label_at in Hl. destruct (subtree_at t p) as [st|] eqn:Hst; [|done]. injection Hl as Hl.
          pose proof (TValid_subtree _ _ _ Hv Hst) as Hvs. destruct st as [lab0 ks]. simpl in Hl. subst lab0.
          by apply adequacy_Data in Hvs as [? _]. }
        destruct HDN as (Γn & Σn & Cn & An & Nn & Un & An' & Nn' & Un' & HDN & ->). simpl in Hobs.
        eapply rtc_transitive; [exact Hy|]. rewrite <-Hpd in Hobs. eapply data_chain_reach; [exact HDN|exact Hobs].
      + (* at a strict prefix: no member of its output [N] at [ρ], before [In(K)] *)
        exfalso. destruct Hsf as (_ & _ & _ & Hclear).
        assert (Hne : y ≠ ld).
        { intros Heq. rewrite Heq in Hyp. rewrite <-Hyp in Hpath. apply Hπ1.
          apply (app_inv_head (pos_path (loc_pos ld))). rewrite app_nil_r. by symmetry. }
        assert (Hrn : rname_at t p = Some NDataR) by (unfold rname_at; by rewrite Hl).
        pose proof (Gen_from_in_data t p v Hg Hrn) as ->.
        assert (HBo : BN t (MkBnd p SOut) = ac_N Ωn') by (unfold BN; simpl; by rewrite (nodeJ_label t p _ _ Hl eq_refl)).
        apply (free_not_reenter t Hv (MkLoc Ld ρ) _ _ Hfree Hfv).
        * rewrite HBo. intros Hx. apply (Hclear Hne _ Hx). simpl. by rewrite Hyp.
        * destruct HK as [HKl _]. unfold BN. simpl. by rewrite (nodeJ_label t c _ _ HKl eq_refl).
    - (* T-LetLoc-Advance-Tags *)
      destruct le as [|la K1| |]; simpl in Hrep, Hsf; try done.
      assert (He : letloc_entry (MkTLabel (RTags τs0 L0) (JExp (MkEJ Θn Gn Ωn (ELetLoc lb (LAdvTags la K1) e0) τn Ωn')))
        = Some (lb, LAdvTags la K1)) by done.
      destruct Hrep as [(Hpb & Hab & ->)|(Hab & _ & (π1 & Hπ1 & Hpath) & _ & _)].
      + assert (Hy' : y = lb) by (destruct y, lb; simpl in *; by subst). subst y.
        exact (back_at p _ lb _ w Hl He eq_refl Hy).
      + exfalso. apply (back_deep p _ lb _ y Hl He Hab); [|exact Hy].
        rewrite Hyp. intros Hpe. rewrite Hpe in Hpath. apply Hπ1.
        apply (app_inv_head (pos_path ρ)). rewrite app_nil_r. by symmetry.
    - (* T-LetLoc-Advance-Field *)
      destruct le as [| | |la K1 j1 t1]; simpl in Hrep, Hsf; try done.
      assert (He : letloc_entry (MkTLabel RField (JExp (MkEJ Θn Gn Ωn (ELetLoc lb (LAdvField la K1 j1 t1) e0) τn Ωn')))
        = Some (lb, LAdvField la K1 j1 t1)) by done.
      destruct Hrep as (Hpb & Hab & ->).
      assert (Hy' : y = lb) by (destruct y, lb; simpl in *; by subst). subst y.
      exact (back_at p _ lb _ w Hl He eq_refl Hy).
    - (* T-LetLoc-After *)
      destruct le as [| |ta|]; simpl in Hrep, Hsf; try done.
      assert (He : letloc_entry (MkTLabel RAfter (JExp (MkEJ Θn Gn Ωn (ELetLoc lb (LAfter ta) e0) τn Ωn')))
        = Some (lb, LAfter ta)) by done.
      destruct Hrep as [(Hpb & Hab & Hta)|(Hab & _ & (π1 & Hπ1 & Hpath) & _ & _)].
      + assert (Hy' : y = lb) by (destruct y, lb; simpl in *; by subst). subst y.
        exact (back_at p _ lb _ w Hl He (f_equal Some Hta) Hy).
      + exfalso. apply (back_deep p _ lb _ y Hl He Hab); [|exact Hy].
        rewrite Hyp. intros Hpe. rewrite Hpe in Hpath. apply Hπ1.
        apply (app_inv_head (pos_path ρ)). rewrite app_nil_r. by symmetry.
  Qed.
End back.

(** ** Small facts the proof reads *)

(** The only edge into a T-App's output is from its input. *)
Lemma Gen_into_app_out t w p : Gen t w (MkBnd p SOut) → rname_at t p = Some NAppR → w = MkBnd p SIn.
Proof.
  intros H Hr. inversion H as [p0 r Hr' Hos Hb|p0 r Hr' Hbr Hb Hb0|p0 r Hr' Hbr Hb Hb0|p0 Hr' Hb Hb0|p0 Hr' Hb0 Hb1
    |p0 Hr' Hb Hb1|p0 i Hr' Hi Hb Hbi|p0 i Hr' Hi Hb Hbi]; subst; try done.
  - rewrite Hr in Hr'. injection Hr' as <-. repeat destruct Hbr as [Hbr|Hbr]; discriminate.
  - rewrite Hr in Hr'. discriminate.
  - rewrite Hr in Hr'. discriminate.
Qed.

Section facts.
  Context {DD : Decls} {FD : list FunDecl}.

  (** A value judgment types its location at its position's type. *)
  Lemma value_TyAt k Θ G Ω vv tv Ω' :
    TValid DD FD k → tconcl k = JExp (MkEJ Θ G Ω (EVal vv) tv Ω') → TyAt DD Θ (loc_pos (lty_loc tv)) (lty_ty tv).
  Proof.
    intros Hv Hc. destruct k as [lab ks]. unfold tconcl in Hc. simpl in Hc.
    shapes Hv; simpl in Hc; try discriminate.
    - injection Hc as ->. apply adequacy_Var in Hv as [Hr _]. destruct G as [Γ Σ C].
      destruct vv as [z|l]; simpl in Hr; [|done]. tauto.
    - injection Hc as ->. apply adequacy_ConcLoc in Hv as [Hr _]. destruct G as [Γ Σ C].
      destruct vv as [z|l]; simpl in Hr; [done|]. destruct Hr as (-> & _ & HT & _). done.
  Qed.
End facts.

Lemma pos_eta ρ : MkPos (pos_region ρ) (pos_path ρ) = ρ.
Proof. by destruct ρ. Qed.


Lemma TyAt_theta {DD : Decls} Θ1 Θ2 ρ τ0 : Θ1 !! pos_region ρ = Θ2 !! pos_region ρ → TyAt DD Θ1 ρ τ0 ↔ TyAt DD Θ2 ρ τ0.
Proof. intros H. unfold TyAt. by rewrite H. Qed.

(** ** lem:claim-below *)

Section below.
  Context {DD : Decls} {FD : list FunDecl}.
  Context (t : rtree TLabel) (Θ : Theta) (G : TyCtx) (Ω : AlCtx) (e : Expr) (τ : LTy) (Ω' : AlCtx).
  Context (Hv : TValid DD FD t) (Hcc : ClauseComplete t) (Hc : tconcl t = JExp (MkEJ Θ G Ω e τ Ω'))
    (Hsc : ScopeDisc e).
  Context (St : Store) (M : MEnv) (Hwf : WfDecl DD) (Hwo : WriteOnce St) (HM : MWF DD Θ M)
    (Hcr : CReal DD Θ St (tc_C G) M) (Hnur : Nursery DD Θ St M (ac_N Ω)) (Huse : ChainsUses (tc_C G) (ac_N Ω))
    (Hstr : Straddler DD Θ (tc_C G) (ac_A Ω) (ac_N Ω)) (Hsort : AOfSort DD Θ (ac_A Ω))
    (Hout : ∀ y, y ∈ ac_U Ω' → pos_path (loc_pos y) = []).

  Lemma cb_E : ExpClause (tconcl t). Proof. by rewrite Hc. Qed.
  Lemma cb_EP : IsExpOrPat (tconcl t). Proof. by rewrite Hc. Qed.
  Lemma cb_theta : judg_theta (tconcl t) = Θ. Proof. by rewrite Hc. Qed.
  Lemma cb_BA : BA t (MkBnd [] SIn) = ac_A Ω.
  Proof. unfold BA. simpl. rewrite (nodeJ_at t [] t eq_refl), Hc. done. Qed.
  Lemma cb_BN : BN t (MkBnd [] SIn) = ac_N Ω.
  Proof. unfold BN. simpl. rewrite (nodeJ_at t [] t eq_refl), Hc. done. Qed.

  Theorem claim_below_core pJ ts xs ef ΘJ ΩJ f locs args τl ΩJ' E0 Lx π :
    label_at t pJ = Some (MkTLabel (RApp ts xs ef) (JExp (MkEJ ΘJ G ΩJ (EApp f locs args) τl ΩJ'))) →
    AEnvEq (ac_A ΩJ) (ac_A Ω) → ac_N ΩJ = ac_N Ω → ac_U ΩJ = ac_U Ω →
    Observe DD Θ (ac_A Ω) (pos_region (loc_pos (lty_loc τl))) [] (OLoc E0) →
    PathOf DD (lty_ty τl) π → π ≠ [] →
    MkLoc Lx (pos_extend (loc_pos (lty_loc τl)) π) ∈ ac_U Ω →
    (∃ DC j τs, π = [MkKey DC j] ∧ InCtors DD (lty_ty τl) DC τs ∧ 1 ≤ j ∧ j ≤ num_factored τs (lty_ty τl)) ∧
    (∃ cx τx ce co,
       MRes DD Θ M (MkLoc Lx (pos_extend (loc_pos (lty_loc τl)) π)) cx ∧
       TyAt DD Θ (pos_extend (loc_pos (lty_loc τl)) π) τx ∧
       VWF DD St (pos_extend (loc_pos (lty_loc τl)) π) cx τx ce ∧ MRes DD Θ M (lty_loc τl) co ∧
       (∀ τπ π'', TypeAt DD (lty_ty τl) π τπ → PathOf DD τπ π'' →
          ∃ i i', root_at ce π'' = Some i ∧ root_at co (π ++ π'') = Some i' ∧ i ≤ i') ∧
       ∃ iπ, root_at co π = Some iπ ∧ cur_idx cx < iπ) ∧
    (∀ ce co, EndOf DD Θ St M (MkLoc Lx (pos_extend (loc_pos (lty_loc τl)) π)) ce → MRes DD Θ M (lty_loc τl) co →
       ∀ τπ π'', TypeAt DD (lty_ty τl) π τπ → PathOf DD τπ π'' →
         ∃ i i', root_at ce π'' = Some i ∧ root_at co (π ++ π'') = Some i' ∧ i ≤ i') ∧
    (∀ cx co iπ, MRes DD Θ M (MkLoc Lx (pos_extend (loc_pos (lty_loc τl)) π)) cx → MRes DD Θ M (lty_loc τl) co →
       root_at co π = Some iπ → cur_idx cx < iπ).
  Proof.
    intros Hl HAJ HNJ HUJ HE0 Hπ Hne HxU.
    set (lout := lty_loc τl) in *. set (ρo := loc_pos lout) in *. set (τo := lty_ty τl) in *.
    (* the call node and its rule *)
    pose proof Hl as Hl'. unfold label_at in Hl'. destruct (subtree_at t pJ) as [sJ|] eqn:HsJ; [|done].
    injection Hl' as HlJ. pose proof (TValid_subtree _ _ _ Hv HsJ) as HvJ. destruct sJ as [labJ ksJ].
    simpl in HlJ. subst labJ.
    destruct ΩJ as [AJ NJ UJ], ΩJ' as [AJ' NJ' UJ']. simpl in HAJ, HNJ, HUJ. subst NJ UJ.
    pose proof HvJ as HvJ'. apply adequacy_App in HvJ' as (HrJ & _).
    assert (Hfacts : locs !! length args = Some lout ∧ TyAt DD ΘJ ρo τo ∧ lout ∈ ac_N Ω ∧
      ¬ InFieldLinks (tc_C G) lout ∧ ObsAt DD ΘJ AJ ρo (OLoc lout) ∧
      (∀ πc, PathOf DD τo πc → πc ≠ [] → ∀ Lx', MkLoc Lx' (pos_extend ρo πc) ∈ ac_N Ω → Lx' = loc_atom lout) ∧
      (∀ l, l ∈ NJ' ↔ l ∈ ac_N Ω ∧ ¬ ∃ π'', PathOf DD τo π'' ∧ l = MkLoc (loc_atom lout) (pos_extend ρo π''))).
    { clear -HrJ. destruct G as [Γ Σ C]. simpl in HrJ.
      destruct HrJ as (_ & _ & _ & _ & _ & _ & Hloc & HTJ & HoutN & HnF & HobsJ & Hoth & _ & HN' & _).
      split_and!; try done. intros πc Hπc Hne Lx' HLx'. by apply (Hoth πc Hπc Hne). }
    destruct Hfacts as (Hloc & HTJ & HoutN & HnF & HobsJ & Hoth & HN').
    (* one region typing at [R_out] *)
    assert (HΘJ : ΘJ !! pos_region ρo = Θ !! pos_region ρo).
    { pose proof (theta_grows (DD := DD) (FD := FD) t pJ _ Hv cb_EP Hl) as Hsub. rewrite cb_theta in Hsub.
      exact (Observe_theta_sub DD _ _ _ _ _ _ Hsub HE0). }
    assert (HT : TyAt DD Θ ρo τo) by (by apply (TyAt_theta ΘJ)).
    assert (Hobs : ObsAt DD Θ (ac_A Ω) ρo (OLoc lout)).
    { unfold ObsAt in *. apply (Observe_proper_1 AJ); [done|]. by apply (Observe_theta DD Θ ΘJ). }
    (* call-disjointness at [J], whose [U] is the root's *)
    assert (HG : G = MkTyCtx (tc_G G) (tc_S G) (tc_C G)) by (by destruct G).
    assert (Hdisj : ∀ π', PathOf DD τo π' → π' ≠ [] → MkLoc (loc_atom lout) (pos_extend ρo π') ∉ ac_U Ω).
    { intros π' Hp' Hn'. pose proof Hl as Hl2. rewrite HG in Hl2.
      eapply call_disjoint_core; [exact Hv|exact Hcc|exact cb_E| |exact Hl2|by do 3 eexists|reflexivity|exact Hp'
        |exact Hn'].
      intros y Hy. rewrite (BU_root_out t Θ G Ω τ Ω' ltac:(by rewrite Hc)) in Hy. by apply Hout. }
    (* A. no [letloc] binds [L_out] *)
    pose proof (app_out_free t Θ G Ω e τ Ω' Hv Hc Hsc pJ _ ΘJ G _ f locs args τl _ Hl eq_refl eq_refl Hloc) as Hfo.
    (* the branch through [In(D)], [In(J)], [Out(J)] *)
    assert (HBJ : HasBnd t pJ) by (apply (HasBnd_nonval t pJ _ _ Hv Hl eq_refl); by intros ? ?).
    pose proof (proj1 (sandwich t Hv Hcc cb_E (MkBnd pJ SIn) HBJ)) as Hfl.
    destruct (proj1 (comparable_iff_branch t (MkBnd [] SIn) (MkBnd pJ SIn)) (or_introl Hfl)) as (Sb & HS & Hin & HJin).
    pose proof (branch_out_mem t Sb pJ (MkBnd pJ SIn) Hv Hcc HS HBJ HJin ltac:(done)) as HJout.
    assert (HBNJ : BN t (MkBnd pJ SIn) = ac_N Ω) by (unfold BN; simpl; by rewrite (nodeJ_label t pJ _ _ Hl eq_refl)).
    assert (HBNJ' : BN t (MkBnd pJ SOut) = NJ') by (unfold BN; simpl; by rewrite (nodeJ_label t pJ _ _ Hl eq_refl)).
    (* B. [π = π'.κ], and lem:claim-ascent at [ρ_out.π'] *)
    destruct (exists_last Hne) as (π' & κ & ->).
    set (ρ1 := pos_extend ρo π').
    assert (HxU1 : MkLoc Lx (pos_extend ρ1 [κ]) ∈ ac_U Ω) by (unfold ρ1; by rewrite pos_extend_app).
    assert (HA0 : Observe DD Θ (ac_A Ω) (pos_region ρ1) [] (OLoc E0)) by exact HE0.
    set (dd := MkLoc (loc_atom lout) (pos_extend ρo (π' ++ [κ]))).
    destruct (ascent_core t Θ G Ω e τ Ω' Hv Hcc Hc Hsc St M (proj2 HM) Hcr Hnur Hstr Hsort Hout Sb ρ1 κ E0 Lx HS Hin HA0
      HxU1) as (c & Hfirst & [(Hfc & HdN & _)|((La & n & ls & ks & cz & Hch & HLaN & _ & _) & _)]).
    2: { (* the chain-mediated alternative is refuted *)
      exfalso.
      assert (HLa : La = loc_atom lout).
      { apply (Hoth (π' ++ [κ]) Hπ Hne La). unfold ρ1 in HLaN. by rewrite pos_extend_app in HLaN. }
      destruct Hch as (τs & Ls & Ls' & Θc & Γc & Σc & Cc & Ac & Nc & Uc & K & args' & tc & Ac' & Nc' & Uc' & tt & a &
        [Hlc Hrc] & _ & _).
      assert (Hdd : MkLoc La (pos_extend ρ1 [κ]) = dd) by (unfold dd, ρ1; by rewrite HLa, pos_extend_app).
      rewrite Hdd in Hlc, Hrc. pose proof Hrc as Hrc'. simpl in Hrc'.
      destruct Hrc' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & HdNc & _ & _ & _ & _ & _ & _ & _ & _ & HNc' & _).
      assert (HdNc' : dd ∉ Nc') by (intros Hx; apply HNc' in Hx as (_ & Hx & _); by apply Hx).
      assert (HBc : BN t (MkBnd c SIn) = Nc) by (unfold BN; simpl; by rewrite (nodeJ_label t c _ _ Hlc eq_refl)).
      assert (HBc' : BN t (MkBnd c SOut) = Nc') by (unfold BN; simpl; by rewrite (nodeJ_label t c _ _ Hlc eq_refl)).
      assert (HddJ' : dd ∉ NJ').
      { intros Hx. apply HN' in Hx as (_ & Hx). apply Hx. exists (π' ++ [κ]). split; [exact Hπ|done]. }
      destruct Hfirst as ((_ & HcS & _) & _ & _).
      destruct (proj2 (proj1 HS) _ _ HcS HJout) as [Hf1|Hf2].
      - (* [In(C) ≺ Out(J)]: [Out(C) ⪯ In(J)], and [C] drops its destination *)
        destruct Hf1 as (HbC & HbJ & Hr1). apply rtc_inv in Hr1 as [Heq|(y & Hg & Hry)]; [discriminate|].
        assert (Hrn : rname_at t c = Some NDataR) by (unfold rname_at; by rewrite Hlc).
        pose proof (Gen_from_in_data t c y Hg Hrn) as ->.
        apply rtc_inv_r in Hry as [Heq|(w & Hrw & Hgw)].
        { injection Heq as ->. rewrite Hl in Hlc. discriminate. }
        assert (Hrj : rname_at t pJ = Some NAppR) by (unfold rname_at; by rewrite Hl).
        pose proof (Gen_into_app_out t w pJ Hgw Hrj) as ->.
        assert (HFl : Flow t (MkBnd c SOut) (MkBnd pJ SIn)) by (split_and!; [exact (proj2 (Gen_BndIn _ _ _ Hg))|exact HBJ|exact Hrw]).
        apply (free_not_reenter t Hv dd _ _ Hfo HFl); [by rewrite HBc'|]. rewrite HBNJ.
        unfold dd. rewrite <-HLa. unfold ρ1 in HLaN. by rewrite pos_extend_app in HLaN.
      - (* [Out(J) ⪯ In(C)]: [J]'s output [N] has no [L_out] descendant *)
        apply (free_not_reenter t Hv dd _ _ Hfo Hf2); [by rewrite HBNJ'|]. by rewrite HBc. }
    (* the direct alternative: [π' = ε] *)
    destruct (decide (π' = [])) as [->|Hπ'].
    2: { exfalso. destruct (PathOf_app_inv _ _ _ Hπ) as (τ0 & Ht0 & _).
         pose proof (Hoth π' (TypeAt_PathOf _ _ _ Ht0) Hπ' Lx HdN) as HLx.
         apply (Hdisj (π' ++ [κ]) Hπ Hne). by rewrite <-HLx. }
    simpl in *. unfold ρ1 in Hfc, HdN. rewrite pos_extend_nil in Hfc, HdN.
    destruct Hfc as (τs & Ls & Ls' & Θc & Γc & Σc & Cc & Ac & Nc & Uc & K & args' & tc & Ac' & Nc' & Uc' & jj &
      HDN & -> & Hj1 & Hjm & _).
    pose proof HDN as [Hlc Hrc]. pose proof Hrc as Hrc'. simpl in Hrc'.
    destruct Hrc' as (_ & HIn & HTc & Hlen & HlenLs & _ & Hfac & _ & _ & HdNc & _ & HLsN & _).
    (* [K]'s node: one region typing, its type the call's result type *)
    assert (HΘc : Θc !! pos_region ρo = Θ !! pos_region ρo).
    { pose proof (theta_grows (DD := DD) (FD := FD) t c _ Hv cb_EP Hlc) as Hsub. rewrite cb_theta in Hsub.
      exact (Observe_theta_sub DD _ _ _ _ _ _ Hsub HE0). }
    assert (Htc : lty_ty tc = τo) by (eapply TyAt_functional; [by apply (TyAt_theta Θc)|exact HT]).
    rewrite Htc in HIn, Hjm, Hfac, HLsN, HlenLs.
    split; [exists K, jj, τs; split_and!; [done|exact HIn|exact Hj1|exact Hjm]|].
    set (κ := MkKey K jj) in *.
    set (C0 := tc_C G) in *.
    assert (HBc : HasBnd t c) by (apply (HasBnd_nonval t c _ _ Hv Hlc eq_refl); by intros ? ?).
    assert (HBNc : BN t (MkBnd c SIn) = Nc) by (unfold BN; simpl; by rewrite (nodeJ_label t c _ _ Hlc eq_refl)).
    assert (HnC : nodeC t c = Some Cc) by (unfold nodeC; by rewrite Hlc).
    (* C. no [letloc] binds [L_d = L_x] *)
    pose proof (rootU_free t Θ G Ω e τ Ω' Hv Hcc Hc Hsc _ HxU) as HfLx. simpl in HfLx.
    (* D. [L_d^{ρ_out} ⪯_C L_out]: lem:entry-follows from [In(D)] to [In(K)] *)
    pose proof (proj1 (sandwich t Hv Hcc cb_E (MkBnd c SIn) HBc)) as Hflc.
    destruct (lem_entry_follows_core (DD := DD) (FD := FD) t _ _ ρo lout Hv cb_EP Hflc
      ltac:(by rewrite cb_BA, cb_theta)) as (l' & Ho' & Hseq & _).
    assert (Hoc : ObsAt DD Θc Ac ρo (OLoc l')).
    { unfold BA in Ho'. simpl in Ho'. rewrite (nodeJ_label t c _ _ Hlc eq_refl) in Ho'. simpl in Ho'.
      rewrite cb_theta in Ho'. unfold ObsAt in *. by apply (Observe_theta DD Θc Θ). }
    assert (HD : UReach t (MkLoc Lx ρo) lout).
    { eapply reach_back; [exact Hv|exact Hc|exact Hsc|exact HfLx|exact HDN|exact Hseq|].
      eapply data_chain_reach; [exact HDN|exact Hoc]. }
    (* E. the walk back from [L_out] runs along root entries *)
    pose proof (UReach_root t Θ G Ω e τ Ω' Hv Hc _ _ HD Hfo) as HDr.
    set (lsK := λ i, default Lx ((Lx :: Ls) !! i)).
    assert (HlsK : ∀ i, i ≤ num_factored τs τo → (Lx :: Ls) !! i = Some (lsK i)).
    { intros i Hi. unfold lsK. destruct ((Lx :: Ls) !! i) eqn:H; [done|].
      apply lookup_ge_None in H. simpl in H. lia. }
    assert (HKN : ∀ i, i ≤ num_factored τs τo → MkLoc (lsK i) ρo ∈ Nc).
    { intros [|i] Hi; [exact HdNc|]. apply (HLsN (S i)); [lia|lia|]. simpl. rewrite Nat.sub_0_r.
      pose proof (HlsK (S i) Hi) as H. simpl in H. exact H. }
    set (Q := λ k, FreeAtom t (lsK k) ∧ MkLoc (lsK k) ρo ∈ ac_N Ω ∧ MkLoc (lsK k) ρo ≠ lout ∧
      RootReach C0 (MkLoc (lsK k) ρo) lout ∧
      (1 ≤ k → ∃ τk, τs !! (k - 1) = Some τk ∧
         C0 !! MkLoc (lsK k) ρo = Some (LAdvField (MkLoc (lsK (k - 1)) ρo) K k (MkLTy τk (MkLoc Lx (pos_extend ρo [MkKey K k])))))).
    assert (HQ : ∀ k, k ≤ jj → Q k).
    { induction k as [|k IH]; intros Hk.
      { split_and!; [exact HfLx|exact HdN| |exact HDr|lia].
        intros Heq. apply (Hdisj [κ] Hπ ltac:(done)). rewrite <-Heq. exact HxU. }
      destruct (IH ltac:(lia)) as (Hfk & HNk & Hnek & Hrk & _).
      destruct (Hfac (S k) ltac:(lia) ltac:(lia)) as (aj & aj1 & τj & Haj & Haj1 & Hτj & HCk).
      rewrite (HlsK (S k) ltac:(lia)) in Haj. injection Haj as <-.
      simpl in Haj1. rewrite Nat.sub_0_r, (HlsK k ltac:(lia)) in Haj1. injection Haj1 as <-.
      simpl in Hτj. rewrite Nat.sub_0_r in Hτj.
      destruct (cenv_decomp (DD := DD) (FD := FD) c t C0 Cc Hv (rb_JC t Θ G Ω e τ Ω' Hc) HnC _ _ HCk)
        as [Hroot0|(a0 & rr & labL & Hca & HlL & HeL)].
      2: { (* a T-LetLoc-Advance-Field enclosing [K] records it: impossible *)
        exfalso.
        destruct (letloc_field_obs t a0 labL _ _ _ _ _ Hv HlL HeL) as (_ & Θa & Ga & Ωa & τa & Ωa' & HJa & Hoa).
        simpl in Hoa.
        assert (HBa : HasBnd t a0).
        { unfold letloc_entry in HeL. destruct (is_letloc_rule (lrule labL)); [|done].
          destruct (lconcl labL) as [jL| | |] eqn:HjL; try done.
          apply (HasBnd_nonval t a0 labL jL Hv HlL HjL). intros v Hve. by rewrite Hve in HeL. }
        pose proof (proj1 (sandwich t Hv Hcc cb_E (MkBnd a0 SIn) HBa)) as Hfla.
        destruct (lem_entry_follows_core (DD := DD) (FD := FD) t _ _ ρo lout Hv cb_EP Hfla
          ltac:(by rewrite cb_BA, cb_theta)) as (l'' & Ho'' & Hseq' & _).
        assert (Hoa' : ObsAt DD (judg_theta (tconcl t)) (BA t (MkBnd a0 SIn)) ρo (OLoc (MkLoc (lsK k) ρo))).
        { unfold BA. simpl. rewrite HJa. simpl. rewrite cb_theta.
          destruct (nodeJ_theta t a0 _ _ _ _ _ HJa) as (labA & HlA & HθA).
          pose proof (theta_grows (DD := DD) (FD := FD) t a0 labA Hv cb_EP HlA) as Hsub.
          rewrite HθA, cb_theta in Hsub.
          unfold ObsAt. apply (Observe_theta DD Θa Θ); [exact (Observe_theta_sub DD _ _ _ _ _ _ Hsub HE0)|exact Hoa]. }
        pose proof (Observe_functional _ _ _ _ _ Ho'' Hoa') as Hl''. injection Hl'' as ->.
        apply rtc_inv_r in Hseq' as [Heq|(x & _ & Hst)]; [exact (Hnek (eq_sym Heq))|].
        destruct Hst as (_ & _ & p1 & lab1 & v & Hl1 & _ & Hsf & _ & Hg1 & Hfv).
        destruct lab1 as [r1 [j1| | |]]; unfold StepFacts in Hsf; simpl in Hsf; try done.
        destruct (ej_e j1) as [| | | | | lb le1 e1 |] eqn:He1; destruct r1; simpl in Hsf; try done.
        1: { destruct Hsf as (_ & _ & Hout1 & _).
          assert (Hrn : rname_at t p1 = Some NDataR) by (unfold rname_at; by rewrite Hl1).
          pose proof (Gen_from_in_data t p1 v Hg1 Hrn) as ->.
          assert (HBo : BN t (MkBnd p1 SOut) = ac_N (ej_out j1))
            by (unfold BN; simpl; by rewrite (nodeJ_label t p1 _ _ Hl1 eq_refl)).
          assert (Hac : Flow t (MkBnd a0 SIn) (MkBnd c SIn))
            by exact (proj1 (sandwich_at t a0 (MkBnd c SIn) Hv Hcc HBa HBc ltac:(rewrite Hca; by eexists))).
          apply (free_not_reenter t Hv (MkLoc (lsK k) ρo) _ _ Hfk (Flow_trans _ _ _ _ Hfv Hac)); [by rewrite HBo|].
          rewrite HBNc. apply HKN. lia. }
        all: destruct Hsf as [Ha _];
          exact (Hfk p1 _ _ (LetlocAt_of_label t p1 _ j1 _ _ _ Hl1 eq_refl eq_refl He1) (eq_sym Ha)). }
      (* the link is a root entry *)
      assert (HfK1 : FreeAtom t (lsK (S k))) by (apply (rootC_free t Θ G Ω e τ Ω' Hv Hc); exact (key_in_names _ _ _ Hroot0)).
      split_and!.
      - exact HfK1.
      - apply (free_pending_root t Θ G Ω e τ Ω' Hv Hcc Hc (MkLoc (lsK (S k)) ρo) (MkBnd c SIn) HfK1 HBc). rewrite HBNc. apply HKN. lia.
      - intros Heq. apply HnF. rewrite <-Heq. by do 4 eexists.
      - apply rtc_inv in Hrk as [Heq|(y & Hy & Hry)]; [by exfalso|].
        destruct (Pred_entry C0 _ _ Hy) as (e' & He' & Hs').
        assert (Hyk : y = MkLoc (lsK (S k)) ρo) by exact (Huse _ _ _ _ _ HNk He' Hroot0 Hs' eq_refl).
        by rewrite <-Hyk.
      - intros _. exists τj. simpl. rewrite Nat.sub_0_r. split; [done|exact Hroot0]. }
    (* F. the [j]-th link's realization: a traversal from [M(L_x)] whose end is [M(L_j)]'s entry at [κ] *)
    destruct (HQ jj ltac:(lia)) as (_ & _ & _ & HRj & Hlj). destruct (Hlj Hj1) as (τj & Hτj & HCj).
    pose proof (Hcr _ _ HCj) as Hre. inversion Hre as [| | |l0' K0' j0' t0' cj c' ck g Hpos0 Hcj Hc' Hpk HVk Hcjeq];
      subst.
    destruct (Hnur _ HdN) as (c0 & Hc0 & _). destruct (Hnur _ HoutN) as (co & Hco & _).
    destruct HT as (τR & HΘR & HtR).
    destruct (MRes_proj (DD := DD) (Θ := Θ) M Lx (pos_region ρo) (pos_path ρo) c0 τR τo [κ] (proj1 HM)
      ltac:(rewrite pos_eta; exact Hc0) HΘR HtR Hπ) as (cx & Hpx & Hcx).
    destruct (proj_preserved (DD := DD) (Θ := Θ) St C0 M ρo K jj lsK (jj - 1) c0 cx (proj2 HM) Hcr
      ltac:(intros i Hi1 Hi2; destruct (HQ i ltac:(lia)) as (_ & _ & _ & _ & Hli); destruct (Hli Hi1) as (τi & _ & Hci);
            exists i, (MkLTy τi (MkLoc Lx (pos_extend ρo [MkKey K i]))); split; [lia|exact Hci])
      Hc0 Hpx (jj - 1) ltac:(lia)) as (c'' & Hc'' & Hp'').
    rewrite (MRes_functional _ _ _ _ (proj2 HM) Hc' Hc'') in Hpk. rewrite Hp'' in Hpk. injection Hpk as <-.
    simpl in HVk.
    (* the traversal's type is the type at [ρ_out.κ]: [K]'s value premise *)
    assert (HTj : TyAt DD Θ (pos_extend ρo [κ]) τj).
    { pose proof Hlc as Hlc'. unfold label_at in Hlc'. destruct (subtree_at t c) as [sc|] eqn:Hsc'; [|done].
      injection Hlc' as Hlc'. pose proof (TValid_subtree _ _ _ Hv Hsc') as Hvc. destruct sc as [labc ksc].
      simpl in Hlc'. subst labc. apply adequacy_Data in Hvc as (_ & Hlenk & Hks).
      destruct (lookup_lt_is_Some_2 args' (jj - 1)) as [v Hvj]; [apply lookup_lt_Some in Hτj; lia|].
      destruct (lookup_lt_is_Some_2 ksc (jj - 1)) as [kc Hkc]; [apply lookup_lt_Some in Hvj; lia|].
      destruct (Hks (jj - 1) v kc Hvj Hkc) as (Hvk & H1 & _).
      destruct (H1 ltac:(rewrite Htc; lia)) as (τj' & Hτj' & Hp). rewrite Hτj in Hτj'. injection Hτj' as <-.
      apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hck & _).
      pose proof (value_TyAt kc _ _ _ _ _ _ Hvk Hck) as HTk. simpl in HTk.
      replace (S (jj - 1)) with jj in HTk by lia. by apply (TyAt_theta Θc). }
    assert (Hbound : ∀ τπ π'', TypeAt DD τo [κ] τπ → PathOf DD τπ π'' →
      ∃ i i', root_at g π'' = Some i ∧ root_at co (κ :: π'') = Some i' ∧ i ≤ i').
    { intros τπ π'' Hτπ Hπ''.
      destruct (RootReach_index_le St C0 M _ _ τo (κ :: π'') Hwo Hcr HM HRj ltac:(by exists τR)
        (PathOf_app _ [κ] _ π'' Hτπ Hπ'') _ co Hcj Hco) as (i & i' & Hi & Hi' & Hle).
      exists i, i'. split_and!; [|done|done]. rewrite <-Hi. apply root_at_proj. by rewrite proj_replace_eq. }
    destruct (vwf_curle _ _ _ _ _ HVk) as [_ Hlt].
    destruct (PathOf_TypeAt _ _ Hπ) as [τκ Hτκ].
    destruct (Hbound τκ [] Hτκ (PathOf_nil _ _)) as (i0 & iκ & Hi0 & Hiκ & Hle0). rewrite root_at_nil in Hi0.
    injection Hi0 as <-.
    split_and!.
    - exists cx, τj, g, co. split_and!; [exact Hcx|exact HTj|exact HVk|exact Hco|exact Hbound|].
      exists iκ. split; [exact Hiκ|lia].
    - intros ce' co' (c1 & τ1 & Hc1 & HT1 & HV1) Hco'.
      rewrite (MRes_functional _ _ _ _ (proj2 HM) Hc1 Hcx) in HV1.
      assert (τ1 = τj) as -> by (eapply TyAt_functional; [exact HT1|exact HTj]). simpl in HV1.
      rewrite (lem_vwf_fun_functional_VWF _ _ _ _ _ _ Hwf Hwo HV1 HVk), (MRes_functional _ _ _ _ (proj2 HM) Hco' Hco).
      exact Hbound.
    - intros cx' co' iπ Hcx' Hco' Hiπ.
      rewrite (MRes_functional _ _ _ _ (proj2 HM) Hcx' Hcx). rewrite (MRes_functional _ _ _ _ (proj2 HM) Hco' Hco) in Hiπ.
      rewrite Hiπ in Hiκ. injection Hiκ as <-. lia.
  Qed.
End below.

(** lem:claim-below, as stated: ⊢data, a write log at the allocated
    positions, a clause-complete derivation of the expression judgment,
    its input [A] and [M] of their sorts, store well-formedness of its input
    components with [M] and [S], binder uniqueness and scope discipline,
    the output [U] at [ε], [A] observing a location at [R_out.ε]; a T-App
    node at [pJ] whose six input components are the root's ([Γ, Σ, C]
    equal, [A] pointwise equal, [N], [U] equal); [L_x^{ρ_out.π} ∈ U],
    [π ≠ ε] a path of the result type. Read: ⊢data with the write log's
    write-once half (traversal uniqueness; write-once also for
    lem:chain-forward), [M]'s sort, constraint realization, swf:nursery,
    swf:chains' use uniqueness, swf:straddler, [A]'s sort, scope
    discipline. Not read: the write log's allocated-positions half, binder
    uniqueness and the other parts of [SinglyBoundAgainst], and the other
    clauses of [StoreWF]. *)
Theorem lem_claim_below DD FD t Θ G Ω e τ Ω' St M Lb Rb pJ ts xs ef ΘJ GJ ΩJ f locs args τl ΩJ' E0 Lx π :
  WfDecl DD → WLog (AllocPos DD Θ M) St →
  TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') →
  AOfSort DD Θ (ac_A Ω) → MWF DD Θ M →
  StoreWF DD Θ (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) M St →
  SinglyBoundAgainst e FD Lb Rb →
  (∀ y, y ∈ ac_U Ω' → pos_path (loc_pos y) = []) →
  Observe DD Θ (ac_A Ω) (pos_region (loc_pos (lty_loc τl))) [] (OLoc E0) →
  label_at t pJ = Some (MkTLabel (RApp ts xs ef) (JExp (MkEJ ΘJ GJ ΩJ (EApp f locs args) τl ΩJ'))) →
  GJ = G → AEnvEq (ac_A ΩJ) (ac_A Ω) → ac_N ΩJ = ac_N Ω → ac_U ΩJ = ac_U Ω →
  PathOf DD (lty_ty τl) π → π ≠ [] →
  MkLoc Lx (pos_extend (loc_pos (lty_loc τl)) π) ∈ ac_U Ω →
  (∃ DC j τs, π = [MkKey DC j] ∧ InCtors DD (lty_ty τl) DC τs ∧ 1 ≤ j ∧ j ≤ num_factored τs (lty_ty τl)) ∧
  (∃ cx τx ce co,
     MRes DD Θ M (MkLoc Lx (pos_extend (loc_pos (lty_loc τl)) π)) cx ∧
     TyAt DD Θ (pos_extend (loc_pos (lty_loc τl)) π) τx ∧
     VWF DD St (pos_extend (loc_pos (lty_loc τl)) π) cx τx ce ∧ MRes DD Θ M (lty_loc τl) co ∧
     (∀ τπ π'', TypeAt DD (lty_ty τl) π τπ → PathOf DD τπ π'' →
        ∃ i i', root_at ce π'' = Some i ∧ root_at co (π ++ π'') = Some i' ∧ i ≤ i') ∧
     ∃ iπ, root_at co π = Some iπ ∧ cur_idx cx < iπ) ∧
  (∀ ce co, EndOf DD Θ St M (MkLoc Lx (pos_extend (loc_pos (lty_loc τl)) π)) ce → MRes DD Θ M (lty_loc τl) co →
     ∀ τπ π'', TypeAt DD (lty_ty τl) π τπ → PathOf DD τπ π'' →
       ∃ i i', root_at ce π'' = Some i ∧ root_at co (π ++ π'') = Some i' ∧ i ≤ i') ∧
  (∀ cx co iπ, MRes DD Θ M (MkLoc Lx (pos_extend (loc_pos (lty_loc τl)) π)) cx → MRes DD Θ M (lty_loc τl) co →
     root_at co π = Some iπ → cur_idx cx < iπ).
Proof.
  intros Hwf Hlog Hv Hcc Hc Hsort HM Hswf Hsb Hout HE0 Hl -> HAJ HNJ HUJ Hπ Hne HxU.
  pose proof Hswf as (_ & Hcr & _ & Hnur & _ & _ & _ & (_ & Huse & _) & _ & _ & _ & Hstr & _).
  exact (claim_below_core t Θ G Ω e τ Ω' Hv Hcc Hc (SinglyBound_ScopeDisc_main _ _ _ _ Hsb) St M Hwf (proj2 Hlog) HM Hcr
    Hnur Huse Hstr Hsort Hout pJ ts xs ef ΘJ ΩJ f locs args τl ΩJ' E0 Lx π Hl HAJ HNJ HUJ HE0 Hπ Hne HxU).
Qed.
