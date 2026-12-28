(** * lem:ready-nursery: constructor bound for retained pending locations

    The Rocq counterpart of Lean's [lem_ready_nursery] and
    [HasType.datacon_N_sub] ([Results/ReadyNursery.lean]).

    The setting is lem:ready-survivor's ([Results/ReadySurvivor.v]): the
    derivation [D] at [Θ], [M] of its sort, swf:constraints, swf:nursery
    and swf:claims-walk at [D]'s input, the T-DataConstructor node [J] at
    [pJ] with [D]'s input environments ([HAJ] pointwise), [⊢data] and [S] a
    write log at [AllocPos M]; besides, swf:entry-max at [D]'s input. [d]
    is the root index [i] of [M(L^ρ) = ⟨i⟩ CF], exhibited by swf:nursery.

    - [rn_rule_N]: T-DataConstructor's pending update exactly as the rule
      writes it: [N' = N − {L^ρ} − {L_j^ρ | L_j ∈ Ls} − N_r] ([dc_N']).
    - [rn_static]: the same at [J], against [D]'s [N]; so [N' ⊆ N].
    - [rn_bound]: every [L_x^ρ ∈ N] (input) has [M(L_x)]'s root index at
      most [i]. swf:entry-max at [E = A(ρ)] bounds it by [M(E)]'s. [p = 0]:
      [M(E) = d_m] of root index [i]. [p > 0]: [M(E) = f_{p-1}], whose
      traversal at [τ] over [S] ends at the constructor's end [f_p]
      (lem:vwf-forward strict at [ε]); were the index above [i],
      lem:ctor-advance-read at [π_x = ε], [n = M(L_x)(ε)] would put it in
      [dom S(ρ)], against swf:nursery. Uniform in [p > 0]; [m = 0] does not
      enter the argument.
    - [lem_ready_nursery_core]: the lemma: [L_x^ρ ∈ N'] gives [L_x ∈ N]
      ([J]'s input), [M(L^ρ)] and [M(L_x)] exhibited and unique, [M(L_x)]'s
      root cell unwritten in [S], and the bound, at every resolution too.
    - [lem_ready_nursery]: lem:ready-survivor's hypotheses and
      swf:entry-max.
    - [lem_ready_nursery_root]: Lean's form ([D = J]).

    Deviations and unused hypotheses.
    - The bound itself ([rn_bound]) holds at every pending member at [ρ]
      of [J]'s input; output membership enters only through [N' ⊆ N].
      This is not [lem_writeonce_datacon]: unwrittenness of the
      root cell is swf:nursery's, read here, not the bound.
    - [lem_ready_nursery] carries all of lem:ready-survivor's hypotheses;
      the sort of [A], swf:claims-disjoint and swf:member-front are not
      used (Lean drops the latter two). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Store Results.Store Syntax Envs Results.Envs
  Resolve Results.Resolve Traversal Results.Traversal Results.VWFMeta Deriv Typing Alloc Results.Alloc StoreWF
  Results.ChainWalk Results.DCStep Results.Inversion Results.CtorAdvanceRead Results.ReadySurvivor.

(** T-DataConstructor's pending-location update at its own components:
    the three subtractions of [Rule_Data]. *)
Lemma rn_rule_N {DD : Decls} τs Ls Ls' Θ G Ω K l args t Ω' :
  Rule_Data DD τs Ls Ls' (MkEJ Θ G Ω (EData K l args) t Ω') →
  ∀ x, x ∈ ac_N Ω' ↔
    x ∈ ac_N Ω ∧ x ≠ l ∧ (∀ a, a ∈ Ls → x ≠ MkLoc a (loc_pos l)) ∧ ¬ dc_Nr DD (lty_ty t) K l x.
Proof.
  destruct G as [Γ Σ C], Ω as [A N U], Ω' as [A' N' U']. cbn [ac_N]. intros Hr.
  exact (dc_N' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr).
Qed.

Section rn.
  Context {DD : Decls} {FD : list FunDecl}.
  (** The derivation [D] and the runtime state (lem:chain-walk's). *)
  Context (D : rtree TLabel) (Θ : Theta) (G : TyCtx) (Ω : AlCtx) (e : Expr) (τ̂ : LTy) (Ω' : AlCtx).
  Context (HvD : TValid DD FD D) (HcD : tconcl D = JExp (MkEJ Θ G Ω e τ̂ Ω')).
  Context (St : Store) (M : MEnv) (HM : MWF DD Θ M)
    (Hcr : CReal DD Θ St (tc_C G) M) (Hnur : Nursery DD Θ St M (ac_N Ω)) (Hwalk : ClaimsWalk DD Θ St M (ac_U Ω)).
  (** The T-DataConstructor node [J] at [pJ], its inputs [D]'s. *)
  Context (pJ : NodeAddr) (τs : list Ty) (Ls Ls' : list Atom) (ΘJ : Theta) (GJ : TyCtx) (ΩJ : AlCtx)
    (K : Con) (l : Loc) (args : list Val) (t : LTy) (ΩJ' : AlCtx).
  Context (HJ : label_at D pJ = Some (MkTLabel (RData τs Ls Ls') (JExp (MkEJ ΘJ GJ ΩJ (EData K l args) t ΩJ'))))
    (HCJ : tc_C GJ = tc_C G) (HAJ : AEnvEq (ac_A ΩJ) (ac_A Ω)) (HNJ : ac_N ΩJ = ac_N Ω) (HUJ : ac_U ΩJ = ac_U Ω).
  (** [⊢data], the write log and swf:entry-max. *)
  Context (Hwf : WfDecl DD) (Hwl : WLog (AllocPos DD Θ M) St) (Hemax : EntryMax DD Θ (ac_A Ω) M (ac_N Ω)).

  Local Notation ρ := (loc_pos l).
  Local Notation τ := (lty_ty t).
  Local Notation p := (length τs - num_factored τs (lty_ty t)).

  (** [J]'s output [N'] against [D]'s [N]. *)
  Lemma rn_static :
    ∀ x, x ∈ ac_N ΩJ' ↔ x ∈ ac_N Ω ∧ x ≠ l ∧ (∀ a, a ∈ Ls → x ≠ MkLoc a ρ) ∧ ¬ dc_Nr DD τ K l x.
  Proof.
    intros x. rewrite <-HNJ.
    exact (rn_rule_N _ _ _ _ _ _ _ _ _ _ _ (cw_rule D HvD pJ τs Ls Ls' ΘJ GJ ΩJ K l args t ΩJ' HJ) x).
  Qed.

  (** The bound at every pending [L_x^ρ] of [J]'s input. *)
  Lemma rn_bound i CF lx cx :
    MRes DD Θ M l (CMk i CF) → loc_pos lx = ρ → lx ∈ ac_N Ω → MRes DD Θ M lx cx → cur_idx cx ≤ i.
  Proof.
    intros Hc Hlx HN Hcx.
    destruct (rs_entry D Θ G Ω e τ̂ Ω' HvD HcD St M HM Hcr Hnur Hwalk pJ τs Ls Ls' ΘJ GJ ΩJ K l args t ΩJ'
      HJ HCJ HAJ HNJ HUJ Hwf Hwl i CF Hc) as (E & fc & HE & Hv & _ & H0 & Hp).
    assert (Hρ : loc_pos lx = MkPos (pos_region ρ) (pos_path ρ)) by (rewrite Hlx; by destruct (loc_pos l)).
    (* swf:entry-max at [ρ] *)
    assert (Hmax : ∀ cE, MRes DD Θ M E cE → cur_idx cx ≤ cur_idx cE).
    { intros cE HcE. exact (Hemax _ _ E lx cx cE HE HN Hρ Hcx HcE). }
    destruct (decide (p = 0)) as [Hp0|Hp0].
    - (* [p = 0]: [M(E) = d_m] *)
      destruct (H0 Hp0) as (dm & _ & Hdm & Hdi & _ & _). rewrite <-Hdi. exact (Hmax dm Hdm).
    - (* [p > 0]: [M(E) = f_{p-1}], strictly below the constructor's end *)
      destruct (Hp ltac:(lia)) as (_ & _ & _ & cE & HcE & HvE).
      pose proof (Hmax cE HcE) as Hle. destruct (vwf_curle _ _ _ _ _ HvE) as [_ Hlt].
      destruct (decide (cur_idx cx ≤ i)) as [?|Hgt]; [done|exfalso].
      destruct (car_cw D Θ G Ω e τ̂ Ω' HvD HcD St M HM Hcr Hnur Hwalk pJ τs Ls Ls' ΘJ GJ ΩJ K l args t ΩJ'
        HJ HCJ HAJ HNJ HUJ Hwl i CF Hc) as (HT & _).
      destruct (lem_ctor_advance_read D Θ G Ω e τ̂ Ω' HvD HcD St M HM Hcr Hnur Hwalk pJ τs Ls Ls' ΘJ GJ ΩJ K l
        args t ΩJ' HJ HCJ HAJ HNJ HUJ Hwf Hwl i CF Hc τ fc [] (cur_idx cx) i (cur_idx fc) Hv HT ltac:(constructor)
        (root_at_nil _) (root_at_nil _) ltac:(lia) ltac:(lia) ltac:(intros _; lia))
        as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hw).
      rewrite pos_extend_nil in Hw.
      destruct (Hnur lx HN) as (cx' & Hcx' & Hun).
      rewrite (MRes_functional _ _ _ _ (proj2 HM) Hcx' Hcx), Hlx in Hun. exact (Hun Hw).
  Qed.

  (** lem:ready-nursery. For [L_x^ρ] in [J]'s output pending-location
      set: [L_x] is in [J]'s input one; [M(L^ρ) = ⟨i⟩ CF] and [M(L_x)]
      exist and are unique; [M(L_x)]'s root cell is unwritten in [S]; its
      root index is at most [i]; the same at every resolution. *)
  Theorem lem_ready_nursery_core lx :
    loc_pos lx = ρ → lx ∈ ac_N ΩJ' →
    lx ∈ ac_N ΩJ ∧
    ∃ i CF cx,
      MRes DD Θ M l (CMk i CF) ∧ (∀ c, MRes DD Θ M l c → c = CMk i CF) ∧
      MRes DD Θ M lx cx ∧ (∀ c, MRes DD Θ M lx c → c = cx) ∧
      cur_idx cx ∉ written_at St ρ ∧ cur_idx cx ≤ i ∧
      (∀ c c', MRes DD Θ M l c → MRes DD Θ M lx c' → cur_idx c' ≤ cur_idx c).
  Proof.
    intros Hlx HN'.
    assert (HN : lx ∈ ac_N Ω) by (apply rn_static in HN' as [? _]; done).
    split; [by rewrite HNJ|].
    destruct (chain_walk_dest D Θ Ω HvD St M HM Hnur pJ τs Ls Ls' ΘJ GJ ΩJ K l args t ΩJ' HJ HNJ)
      as (i & CF & Hc & Hcuniq & _).
    destruct (Hnur lx HN) as (cx & Hcx & Hun). rewrite Hlx in Hun.
    exists i, CF, cx. split_and!; [exact Hc|exact Hcuniq|exact Hcx| |exact Hun| |].
    - intros c Hc'. exact (MRes_functional _ _ _ _ (proj2 HM) Hc' Hcx).
    - exact (rn_bound i CF lx cx Hc Hlx HN Hcx).
    - intros c c' H1 H2. rewrite (Hcuniq c H1). exact (rn_bound i CF lx c' Hc Hlx HN H2).
  Qed.
End rn.

(** ** The source's statement *)

(** lem:ready-nursery: lem:ready-survivor's hypotheses, with swf:entry-max
    besides. The sort of [A], swf:claims-disjoint and swf:member-front are
    not used. *)
Theorem lem_ready_nursery {DD : Decls} {FD : list FunDecl} (D : rtree TLabel) Θ G Ω e τ̂ Ω' St M
    pJ τs Ls Ls' ΘJ GJ ΩJ K l args t ΩJ' lx :
  WfDecl DD → WLog (AllocPos DD Θ M) St →
  TValid DD FD D → tconcl D = JExp (MkEJ Θ G Ω e τ̂ Ω') →
  AOfSort DD Θ (ac_A Ω) → MWF DD Θ M →
  CReal DD Θ St (tc_C G) M → Nursery DD Θ St M (ac_N Ω) → ClaimsWalk DD Θ St M (ac_U Ω) →
  ClaimsDisjoint DD Θ St M (ac_U Ω) → MemberFront DD Θ St (ac_A Ω) M (ac_N Ω) (ac_U Ω) →
  EntryMax DD Θ (ac_A Ω) M (ac_N Ω) →
  label_at D pJ = Some (MkTLabel (RData τs Ls Ls') (JExp (MkEJ ΘJ GJ ΩJ (EData K l args) t ΩJ'))) →
  tc_C GJ = tc_C G → AEnvEq (ac_A ΩJ) (ac_A Ω) → ac_N ΩJ = ac_N Ω → ac_U ΩJ = ac_U Ω →
  loc_pos lx = loc_pos l → lx ∈ ac_N ΩJ' →
  lx ∈ ac_N ΩJ ∧
  ∃ i CF cx,
    MRes DD Θ M l (CMk i CF) ∧ (∀ c, MRes DD Θ M l c → c = CMk i CF) ∧
    MRes DD Θ M lx cx ∧ (∀ c, MRes DD Θ M lx c → c = cx) ∧
    cur_idx cx ∉ written_at St (loc_pos l) ∧ cur_idx cx ≤ i ∧
    (∀ c c', MRes DD Θ M l c → MRes DD Θ M lx c' → cur_idx c' ≤ cur_idx c).
Proof.
  intros Hwf Hwl HvD HcD _ HM Hcr Hnur Hwalk _ _ Hemax HJ HCJ HAJ HNJ HUJ.
  exact (lem_ready_nursery_core D Θ G Ω e τ̂ Ω' HvD HcD St M HM Hcr Hnur Hwalk pJ τs Ls Ls' ΘJ GJ ΩJ K l args t ΩJ'
    HJ HCJ HAJ HNJ HUJ Hwf Hwl Hemax lx).
Qed.

(** ** [D = J]: Lean's form *)

(** [J] the root of a valid derivation at [Θ]; [⊢data], [M] of its sort,
    [S] a write log at [AllocPos M], swf:constraints, swf:nursery,
    swf:claims-walk and swf:entry-max at [J]'s input; [L_x^ρ ∈ N']. *)
Theorem lem_ready_nursery_root {DD : Decls} {FD : list FunDecl} (tr : rtree TLabel) Θ G Ω K l vs τ̂ Ω' St M lx :
  TValid DD FD tr → tconcl tr = JExp (MkEJ Θ G Ω (EData K l vs) τ̂ Ω') →
  WfDecl DD → MWF DD Θ M → WLog (AllocPos DD Θ M) St →
  CReal DD Θ St (tc_C G) M → Nursery DD Θ St M (ac_N Ω) → ClaimsWalk DD Θ St M (ac_U Ω) →
  EntryMax DD Θ (ac_A Ω) M (ac_N Ω) →
  loc_pos lx = loc_pos l → lx ∈ ac_N Ω' →
  ∀ c c', MRes DD Θ M l c → MRes DD Θ M lx c' → cur_idx c' ≤ cur_idx c.
Proof.
  intros Hv Hct Hwf HM Hwl Hcr Hnur Hwalk Hemax Hlx HN'.
  destruct (tinv_data tr Θ G Ω K l vs τ̂ Ω' Hv Hct) as (τs & Ls & Ls' & ks & -> & _).
  destruct (lem_ready_nursery_core _ Θ G Ω (EData K l vs) τ̂ Ω' Hv Hct St M HM Hcr Hnur Hwalk [] τs Ls Ls' Θ G Ω
    K l vs τ̂ Ω' eq_refl eq_refl (AEnvEq_of_eq _ _ eq_refl) eq_refl eq_refl Hwf Hwl Hemax lx Hlx HN')
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hall).
  exact Hall.
Qed.
