(** * lem:write-once: the single-step store effect

    The Rocq counterpart of Lean's [lem_write_once] and [WriteOnceB]
    ([Results/WriteOnceStep.lean]), at the source's hypotheses: [⊢data],
    [S] a write log at [AllocatedPositions(M)], [M] a location map of its
    sort ([MWF], the formation reading of "location map", as Lean's
    [MEnv.WF]), a valid derivation [t] of the expression judgment at the
    root input [Γ;Σ;C], [A;N;U], [StoreWF] at that same input, and an
    actual contextual step [⟨Θ;S;M;e⟩ ⟶ ⟨Θ'';S'';M'';e''⟩].

    - [WriteOnceB], case B, read off the step's own data: the step's
      evaluation context [E] and redex [K(l, v⃗)] ([e = E[K(l, v⃗)]],
      [e'' = E[l]]), the step's [BasicStep] at that redex with the step's
      outputs, [Θ'' = Θ], [M'' = M]; the destination's resolution
      [M(l) = ⟨i⟩CF], unique, so [i] is the root index the step's own
      D-DataConstructor premise read; [S'' = S · (R.π[i], K)] and
      [R.π[i] ∉ addrs S]; the node [k] of [t] at [ctx_addr E] (reached
      through [let] first premises only, [LetPath]) is a valid
      T-DataConstructor instance at the redex, at the root's [Θ] and
      typing context, with input allocation context equal to the root's
      ([AlCtxEq]: [A] up to [AEnvEq], [N] and [U] equal), [l] in its input
      [N] and not in its own output [N'].
    - [write_once_core]: the theorem with [StoreWF] replaced by the one
      clause read, swf:nursery, at the root input; [⊢data] and the write
      log dropped.
    - [lem_write_once]: the source's statement: A ([S'' = S]) or B, and not
      both.
    - [write_once_store_iff]: the step's own decomposition: [S'' = S]
      exactly when its redex is not a constructor application, and
      otherwise [|S''| = |S| + 1].

    The route is the source's. [step_inv] gives the step's decomposition
    ([D-Ctx] over one basic contraction); [step_store_basic] is the case
    list (only D-DataConstructor changes the store); [descent_node]
    (lem:descent) reads the redex's node and its input components off the
    root's, T-Let passing them to its first premise; [tinv_data]
    (lem:inversion) makes it a T-DataConstructor instance; [Rule_Data]'s
    own conjuncts give [l ∈ N] and [N'] without [l]; swf:nursery at the
    root input, at [l ∈ N], with the resolution's uniqueness, gives
    [i ∉ dom(S(R.π))]. No invariant is read at an interior node, and no
    configuration well-formedness or preservation result is used.

    Unused source hypotheses: [⊢data] and the write log (kept in
    [lem_write_once], as Lean keeps them). Of [StoreWF], only swf:nursery
    is read. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Resolve Results.Resolve Traversal Deriv Results.Deriv Chains Typing
  Results.Typing Alloc StoreWF Dynamic Results.Dynamic Results.Inversion Results.Descent Results.AllocPosStep
  Results.DCStep.

Section write_once.
  Context {DD : Decls} {FD : list FunDecl}.

  (** Case B, read off the step's own data and the derivation [t]. *)
  Definition WriteOnceB (t : rtree TLabel) (Θ : Theta) (G : TyCtx) (Ω : AlCtx) (S : Store) (M : MEnv) (e : Expr)
      (Θ'' : Theta) (S'' : Store) (M'' : MEnv) (e'' : Expr) : Prop :=
    ∃ E K l vs i CF k τs Ls Ls' ks Ω0 τ0 Ω0',
      e = fill E (EData K l vs) ∧ e'' = fill E (EVal (VLoc l)) ∧
      BasicStep DD FD Θ S M E (EData K l vs) Θ'' S'' M'' (EVal (VLoc l)) ∧ Θ'' = Θ ∧ M'' = M ∧
      MRes DD Θ M l (CMk i CF) ∧ (∀ c, MRes DD Θ M l c → c = CMk i CF) ∧
      S'' = snoc S (MkAddr (loc_pos l) i) K ∧ MkAddr (loc_pos l) i ∉ addrs S ∧
      subtree_at t (ctx_addr E) = Some k ∧ LetPath t (ctx_addr E) ∧ TValid DD FD k ∧
      k = RNode (MkTLabel (RData τs Ls Ls') (JExp (MkEJ Θ G Ω0 (EData K l vs) τ0 Ω0'))) ks ∧
      Rule_Data DD τs Ls Ls' (MkEJ Θ G Ω0 (EData K l vs) τ0 Ω0') ∧
      AlCtxEq Ω0 Ω ∧ l ∈ ac_N Ω0 ∧ l ∉ ac_N Ω0'.

  (** A and B exclude each other: B appends one event. *)
  Lemma write_once_excl t Θ G Ω S M e Θ'' S'' M'' e'' :
    ¬ (S'' = S ∧ WriteOnceB t Θ G Ω S M e Θ'' S'' M'' e'').
  Proof.
    intros [-> (E & K & l & vs & i & CF & k & τs & Ls & Ls' & ks & Ω0 & τ0 & Ω0' & _ & _ & _ & _ & _ & _ & _ & HS & _)].
    apply (f_equal length) in HS. unfold snoc in HS. rewrite length_app in HS. simpl in HS. lia.
  Qed.

  (** The theorem at the one [StoreWF] clause it reads. *)
  Theorem write_once_core t Θ Γ Σ C A N U e τ̂ Ω' S M Θ'' S'' M'' e'' :
    MWF DD Θ M →
    TValid DD FD t → tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e τ̂ Ω') →
    Nursery DD Θ S M N →
    Step DD FD (MkCfg Θ S M e) (MkCfg Θ'' S'' M'' e'') →
    S'' = S ∨ WriteOnceB t Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) S M e Θ'' S'' M'' e''.
  Proof.
    intros HM Hv Hc Hn Hs.
    apply step_inv in Hs as (Θ0 & S0 & M0 & E & r & Θ1 & S1 & M1 & r' & Hc0 & Hc1 & Hb).
    injection Hc0 as <- <- <- ->. injection Hc1 as <- <- <- ->.
    destruct (step_store_basic _ _ _ _ _ _ _ _ _ Hb) as [->|(K & l & vs & i & CF & -> & -> & -> & -> & Hres & ->)];
      [by left|right].
    destruct (descent_node E t Θ _ _ (EData K l vs) τ̂ Ω' Hv Hc) as (k & Ω0 & τ0 & Ω0' & Hk & Hvk & Hck & HΩ & Hp).
    destruct (tinv_data k Θ _ Ω0 K l vs τ0 Ω0' Hvk Hck) as (τs & Ls & Ls' & ks & Hkeq & Hr & _).
    destruct Ω0 as [A0 N0 U0], Ω0' as [A0' N0' U0'].
    destruct HΩ as (HA0 & HN0 & HU0). simpl in HA0, HN0, HU0. subst N0 U0.
    assert (HlN : l ∈ N) by exact (dc_dest_N τs Ls Ls' Θ Γ Σ C A0 N U K l vs τ0 A0' N0' U0' Hr).
    assert (HlN' : l ∉ N0').
    { dc_parts Hr. intros Hin. apply Hr19 in Hin as (_ & Hne & _). done. }
    assert (Huniq : ∀ c, MRes DD Θ M l c → c = CMk i CF).
    { intros c Hc'. exact (MRes_functional _ _ _ _ (proj2 HM) Hc' Hres). }
    destruct (Hn l HlN) as (c & Hc' & Hunw). rewrite (Huniq c Hc') in Hunw. simpl in Hunw.
    rewrite written_at_spec in Hunw.
    exists E, K, l, vs, i, CF, k, τs, Ls, Ls', ks, (MkAlCtx A0 N U), τ0, (MkAlCtx A0' N0' U0').
    refine (conj eq_refl (conj eq_refl (conj Hb (conj eq_refl (conj eq_refl (conj Hres (conj Huniq
      (conj eq_refl (conj Hunw (conj Hk (conj Hp (conj Hvk (conj Hkeq (conj Hr (conj _ (conj HlN HlN')))))))))))))))).
    split_and!; simpl; done.
  Qed.

  (** lem:write-once. Exactly one of A and B. *)
  Theorem lem_write_once t Θ Γ Σ C A N U e τ̂ Ω' S M Θ'' S'' M'' e'' :
    WfDecl DD → WLog (AllocPos DD Θ M) S → MWF DD Θ M →
    TValid DD FD t → tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e τ̂ Ω') →
    StoreWF DD Θ Σ C A N U M S →
    Step DD FD (MkCfg Θ S M e) (MkCfg Θ'' S'' M'' e'') →
    (S'' = S ∨ WriteOnceB t Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) S M e Θ'' S'' M'' e'') ∧
    ¬ (S'' = S ∧ WriteOnceB t Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) S M e Θ'' S'' M'' e'').
  Proof.
    intros _ _ HM Hv Hc Hswf Hs. split; [|apply write_once_excl].
    destruct Hswf as (_ & _ & _ & Hn & _). by eapply write_once_core.
  Qed.

  (** The step's own decomposition decides the case. *)
  Theorem write_once_store_iff Θ S M e Θ'' S'' M'' e'' :
    Step DD FD (MkCfg Θ S M e) (MkCfg Θ'' S'' M'' e'') →
    ∃ E r r', e = fill E r ∧ e'' = fill E r' ∧ BasicStep DD FD Θ S M E r Θ'' S'' M'' r' ∧
      (S'' = S ↔ ¬ ∃ K l vs, r = EData K l vs) ∧
      ((∃ K l vs, r = EData K l vs) → length S'' = length S + 1).
  Proof.
    intros Hs. apply step_inv in Hs as (Θ0 & S0 & M0 & E & r & Θ1 & S1 & M1 & r' & Hc0 & Hc1 & Hb).
    injection Hc0 as <- <- <- ->. injection Hc1 as <- <- <- ->. exists E, r, r'. split_and!; [done|done|done| |].
    - destruct (step_store_basic _ _ _ _ _ _ _ _ _ Hb) as [->|(K & l & vs & i & CF & -> & _ & _ & _ & _ & ->)].
      + split; [|done]. intros _ (K & l & vs & ->).
        destruct (dc_step_inv _ _ _ _ _ _ _ _ _ _ _ Hb) as (i & CF & _ & _ & _ & _ & HS).
        apply (f_equal length) in HS. unfold snoc in HS. rewrite length_app in HS. simpl in HS. lia.
      + split; [|intros Hn; exfalso; apply Hn; exists K, l, vs; done]. intros HS.
        apply (f_equal length) in HS. unfold snoc in HS. rewrite length_app in HS. simpl in HS. lia.
    - intros (K & l & vs & ->). destruct (dc_step_inv _ _ _ _ _ _ _ _ _ _ _ Hb) as (i & CF & _ & _ & _ & _ & ->).
      unfold snoc. rewrite length_app. simpl. lia.
  Qed.
End write_once.
