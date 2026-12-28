(** * lem:ctor-out-entry: allocation entries after construction

    The Rocq counterpart of Lean's [lem_ctor_out_entry]
    ([Results/CtorOutEntry.lean]).

    The setting is lem:constructor-frontier-clear's ([Results.ConstructorFrontierClear],
    section [cfc], which is lem:constructor-claim-below's [ccb]): a
    T-DataConstructor [J] of [t] at [pJ] whose [C], [A] (pointwise), [N]
    and [U] are the root's, at destination [L^{R.π}] with
    [τ = typeAt(τ_R, π)]. [S⁺ = S · (R.π[i], K)] at the destination's
    resolution [M(L^{R.π}) = ⟨i⟩CF], and [f] is lem:chain-walk's result
    cursor over [S⁺].

    Exports.
    - [FPlus DD S ρ' c τ' F] (top level): the TeX's [F⁺] as a relation,
      [VWF S ρ' c τ' F ∨ (c(ε) ∉ dom S(ρ') ∧ F = c)], with explicit case
      witnesses; [FPlus_exclusive] (a traversal reads its root cell,
      [VWF_root_written]), [FPlus_functional] (lem:vwf-fun (1)),
      [FPlus_exists] (from the traversal-or-unwritten disjunction), and
      [FPlus_source] (under that disjunction, [F⁺] is "the traversal's own
      end where one is derivable and [c] where none is", the TeX's
      reading).
    - [coe_mres_proj] (top level): def:mresolve extended by a path of the
      resolved position's type ([MRes_proj], at a general [l]).
    - [coe_ty] (section): [typeAt(τ, π')] is the type of [R.π.π'] at the
      root's [Θ] ([cfc_ty], [TypeAt_app]).
    - [ctor_out_entry_core i CF]: at the destination's resolution, with no
      freshness hypothesis: the unique end [f]; [R.π[i] ∉ addrs S] and
      [S⁺] a write log (swf:nursery, through [cfc_post]); and at every
      path [π'] of [τ], with [i_{π'} = ⟨i⟩CF↓π'] and [τ' = typeAt(τ, π')]
      typed at [R.π.π'] by the root's [Θ]: (1) lem:ctor-out-pending items 1
      and 2; (2) [M] resolves [L^{R.π.π'}] to [i_{π'}], uniquely; (3) the
      traversal-or-unwritten disjunction over [S⁺]; [F⁺] exists, is
      functional, and is [Front] read at [S⁺] and [N']; and
      [F⁺_ε = f].
    - [lem_ctor_out_entry i CF]: the source-facing statement, with the
      TeX's freshness hypothesis [R.π[i] ∉ addrs S]; it is unused
      (swf:nursery derives it, as in lem:cover-datacon's and
      lem:constructor-frontier-clear's statements).
    - [ctor_out_entry_exists]: the same at the destination's resolution,
      exhibited and unique ([chain_walk_dest]).
    - [ctor_out_entry_step]: at an actual D-DataConstructor step
      [K(l, v⃗)] at the root's [Θ] and [M], its store is [S⁺] at the same
      [i] ([dc_step]), so the conclusion holds at the step's store.

    Route (as the TeX and Lean). Item 1 is [lem_ctor_out_pending] (store
    free). The types are read at the root's [Θ]: [cfc_ty] at [R.π] and
    [TypeAt_app] at [R.π.π'], the type of the position itself. (2) is
    [coe_mres_proj] at the resolution of [l]. (3) reads lem:vwf-decomp on
    lem:chain-walk's tree at every path, [ε] included: case 2's occurrence
    is a valid subderivation from [i_{π'}] at [typeAt(τ, π')] over [S⁺]
    (the first alternative); in case 1, [f↓π' = i_{π'}], and
    cor:constructor-frontier-clear-post ([cfc_post]) bounds every written
    index of [S⁺(R.π.π')] strictly below [f(π') = i_{π'}(ε)], so
    [i_{π'}(ε)] is unwritten there (the second alternative, a positive
    witness). [F⁺] against [Front]: [L^{R.π.π'} ∉ N'] (item 1) selects
    [Front]'s two non-pending cases; [WriteOnce S⁺] holds; types agree by
    [TyAt_functional]; "no traversal" follows from an unwritten root by
    [VWF_root_written], and conversely through (3).

    Deviations. [FPlus] takes [DD] explicitly: none of its other
    arguments mention [DD]. The root-tag lemma is the existing
    [VWF_root_written] ([Results.Alloc]), not a new [coe_] lemma. (3) is read
    off the one decomposition at every path, [π' = ε] included (there
    lem:vwf-decomp's case 2 holds, the root occurrence itself; no case
    split on [π'] is needed); [F⁺_ε = f] is separately the chain-walk
    traversal and lem:vwf-fun (1), as the TeX's. The Lean's [∀ τ'] in (3)
    is the exhibited [τ' = typeAt(τ, π')] (functional). Not assumed:
    AllocWF or StoreWF of the output components or of [S⁺], restoration,
    frontier totality, a decision of traversal existence, default
    projections or indices. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Store Results.Store Syntax Envs Results.Envs Resolve
  Results.Resolve Traversal Results.Traversal Results.VWFMeta Results.MaxStamp Deriv Typing Dynamic Results.Typing
  Admission Alloc Results.Alloc StoreWF Results.StoreWF Results.ChainWalk Results.ConstructorClaimBelow
  Results.ReadySurvivor Results.ParentNodeClear Results.RootClear Results.DCStep Results.EntryFollows
  Results.ConstructorFrontierClear Results.CtorOutPending.

(** ** [F⁺] as a relation *)

(** [F⁺]: the end of a derivable traversal from [c] at [τ'] over [S] at
    [ρ'], or [c] itself where [c]'s root index is unwritten at [ρ']. *)
Definition FPlus (DD : Decls) (S : Store) (ρ' : Pos) (c : cursor) (τ' : Ty) (F : cursor) : Prop :=
  VWF DD S ρ' c τ' F ∨ (cur_idx c ∉ written_at S ρ' ∧ F = c).

Section fplus.
  Context {DD : Decls}.

  (** The two alternatives exclude each other: a traversal reads its root
      cell. *)
  Lemma FPlus_exclusive S ρ' c τ' F :
    ¬ (VWF DD S ρ' c τ' F ∧ cur_idx c ∉ written_at S ρ' ∧ F = c).
  Proof. intros (Hv & Hn & _). exact (Hn (VWF_root_written _ _ _ _ _ Hv)). Qed.

  (** lem:vwf-fun (1). *)
  Lemma FPlus_functional S ρ' c τ' F1 F2 :
    WfDecl DD → WriteOnce S → FPlus DD S ρ' c τ' F1 → FPlus DD S ρ' c τ' F2 → F1 = F2.
  Proof.
    intros Hwf Hwo [H1|[Hn1 ->]] [H2|[Hn2 ->]].
    - exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ Hwf Hwo H1 H2).
    - by destruct (Hn2 (VWF_root_written _ _ _ _ _ H1)).
    - by destruct (Hn1 (VWF_root_written _ _ _ _ _ H2)).
    - done.
  Qed.

  (** [F⁺] exists wherever the traversal-or-unwritten disjunction holds. *)
  Lemma FPlus_exists S ρ' c τ' :
    (∃ g, VWF DD S ρ' c τ' g) ∨ cur_idx c ∉ written_at S ρ' → ∃ F, FPlus DD S ρ' c τ' F.
  Proof. intros [[g Hg]|Hn]; [exists g; by left|exists c; by right]. Qed.

  (** Under the disjunction, [F⁺] is the TeX's reading: the traversal's own
      end where one is derivable, and [c] where none is. *)
  Lemma FPlus_source S ρ' c τ' F :
    (∃ g, VWF DD S ρ' c τ' g) ∨ cur_idx c ∉ written_at S ρ' →
    FPlus DD S ρ' c τ' F ↔ (VWF DD S ρ' c τ' F ∨ ((¬ ∃ g, VWF DD S ρ' c τ' g) ∧ F = c)).
  Proof.
    intros Hdisj. split.
    - intros [Hv|[Hn ->]]; [by left|right]. split; [|done].
      intros [g Hg]. exact (Hn (VWF_root_written _ _ _ _ _ Hg)).
    - intros [Hv|[Hno ->]]; [by left|].
      destruct Hdisj as [Hex|Hn]; [by destruct (Hno Hex)|by right].
  Qed.
End fplus.

(** ** Resolution along a path (def:mresolve) *)

Lemma coe_mres_proj {DD : Decls} {Θ : Theta} M l c τR τ π' :
  MKeysTyped DD Θ M → MRes DD Θ M l c →
  Θ !! pos_region (loc_pos l) = Some τR → TypeAt DD τR (pos_path (loc_pos l)) τ → PathOf DD τ π' →
  ∃ c2, proj c π' = Some c2 ∧ MRes DD Θ M (MkLoc (loc_atom l) (pos_extend (loc_pos l) π')) c2.
Proof. destruct l as [L [R π]]. simpl. intros. by eapply MRes_proj. Qed.

(** ** The setting *)

Section coe.
  Context {DD : Decls} {FD : list FunDecl}.
  Context (t : rtree TLabel) (Θ : Theta) (G : TyCtx) (Ω : AlCtx) (e : Expr) (τ̂ : LTy) (Ω' : AlCtx).
  Context (Hv : TValid DD FD t) (Hcc : ClauseComplete t) (Hc : tconcl t = JExp (MkEJ Θ G Ω e τ̂ Ω')).
  Context (St : Store) (M : MEnv) (Lb : Atom) (Rb : Region).
  Context (Hwf : WfDecl DD) (Hwl : WLog (AllocPos DD Θ M) St) (Hsort : AOfSort DD Θ (ac_A Ω)) (HM : MWF DD Θ M)
    (Hswf : StoreWF DD Θ (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) M St)
    (Hsb : SinglyBoundAgainst e FD Lb Rb) (Hout : ∀ y, y ∈ ac_U Ω' → pos_path (loc_pos y) = []).
  Context (pJ : NodeAddr) (τs : list Ty) (Ls Ls' : list Atom) (ΘJ : Theta) (GJ : TyCtx) (ΩJ : AlCtx)
    (K : Con) (l : Loc) (args : list Val) (tJ : LTy) (ΩJ' : AlCtx).
  Context (HJ : label_at t pJ = Some (MkTLabel (RData τs Ls Ls') (JExp (MkEJ ΘJ GJ ΩJ (EData K l args) tJ ΩJ'))))
    (HCJ : tc_C GJ = tc_C G) (HAJ : AEnvEq (ac_A ΩJ) (ac_A Ω)) (HNJ : ac_N ΩJ = ac_N Ω) (HUJ : ac_U ΩJ = ac_U Ω).
  Context (E0 : Loc) (HE0 : Observe DD Θ (ac_A Ω) (pos_region (loc_pos l)) [] (OLoc E0)).

  Local Notation ρ := (loc_pos l).
  Local Notation L := (loc_atom l).
  Local Notation τ := (lty_ty tJ).
  Local Notation Sp i := (snoc St (MkAddr (loc_pos l) i) K).

  (** The position's type at the root's [Θ]: [typeAt(τ, π')] at [R.π.π']. *)
  Lemma coe_ty π' τ' : TypeAt DD τ π' τ' → TyAt DD Θ (pos_extend ρ π') τ'.
  Proof.
    intros Ht.
    destruct (cfc_ty t Θ G Ω e τ̂ Ω' Hv Hc St M Hswf pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ HCJ HAJ HNJ HUJ)
      as (τR & HR & HtR).
    exists τR. split; [exact HR|]. exact (TypeAt_app _ _ _ _ _ HtR Ht).
  Qed.

  (** ** The core, with no freshness hypothesis *)

  Theorem ctor_out_entry_core i CF :
    MRes DD Θ M l (CMk i CF) →
    ∃ f, VWF DD (Sp i) ρ (CMk i CF) τ f ∧ (∀ f', VWF DD (Sp i) ρ (CMk i CF) τ f' → f' = f) ∧
    MkAddr ρ i ∉ addrs St ∧ WLog (AllocPos DD Θ M) (Sp i) ∧
    ∀ π', PathOf DD τ π' → ∃ iπ τ',
      proj (CMk i CF) π' = Some iπ ∧ TypeAt DD τ π' τ' ∧ TyAt DD Θ (pos_extend ρ π') τ' ∧
      (* (1) lem:ctor-out-pending items 1, 2 *)
      ObsAt DD Θ (ac_A ΩJ') (pos_extend ρ π') (OLoc (MkLoc L (pos_extend ρ π'))) ∧
      MkLoc L (pos_extend ρ π') ∉ ac_N ΩJ' ∧
      (* (2) the resolution, unique *)
      MRes DD Θ M (MkLoc L (pos_extend ρ π')) iπ ∧ (∀ c, MRes DD Θ M (MkLoc L (pos_extend ρ π')) c → c = iπ) ∧
      (* (3) the proposition itself *)
      ((∃ g, VWF DD (Sp i) (pos_extend ρ π') iπ τ' g) ∨ cur_idx iπ ∉ written_at (Sp i) (pos_extend ρ π')) ∧
      (* F⁺: exists, unique, the TeX's reading, and Front read at S⁺ and N' *)
      (∃ F, FPlus DD (Sp i) (pos_extend ρ π') iπ τ' F) ∧
      (∀ F1 F2, FPlus DD (Sp i) (pos_extend ρ π') iπ τ' F1 → FPlus DD (Sp i) (pos_extend ρ π') iπ τ' F2 → F1 = F2) ∧
      (∀ F, FPlus DD (Sp i) (pos_extend ρ π') iπ τ' F ↔
              Front DD Θ (Sp i) M (ac_N ΩJ') (MkLoc L (pos_extend ρ π')) F) ∧
      (* F⁺_ε = f *)
      (π' = [] → iπ = CMk i CF ∧ τ' = τ ∧ FPlus DD (Sp i) ρ (CMk i CF) τ f ∧
         ∀ F, FPlus DD (Sp i) ρ (CMk i CF) τ F → F = f).
  Proof.
    intros Hcl.
    pose proof (cfc_ty t Θ G Ω e τ̂ Ω' Hv Hc St M Hswf pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ HCJ HAJ HNJ HUJ)
      as HT.
    (* lem:chain-walk's traversal and tree over [S⁺] *)
    destruct (lem_chain_walk t Θ G Ω e τ̂ Ω' Hv Hc St M HM ltac:(apply Hswf)
      ltac:(apply Hswf) ltac:(apply Hswf) pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ
      ΩJ' HJ HCJ HAJ HNJ HUJ i CF Hwl Hcl) as (_ & _ & _ & _ & _ & _ & f & tr & Hf & Htr & Hctr & _).
    (* cor:constructor-frontier-clear-post at [f] *)
    destruct (cfc_post t Θ G Ω e τ̂ Ω' Hv Hcc Hc St M Lb Rb Hwf Hwl Hsort HM Hswf Hsb Hout pJ τs Ls Ls' ΘJ GJ ΩJ K l
      args tJ ΩJ' HJ HCJ HAJ HNJ HUJ E0 HE0 i CF τ f Hcl HT Hf) as (Hfr & Hwl' & _ & _ & _ & _ & _ & Hb).
    assert (Hwo : WriteOnce (Sp i)) by apply Hwl'.
    assert (Huniq : ∀ f', VWF DD (Sp i) ρ (CMk i CF) τ f' → f' = f).
    { intros f' Hf'. exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ Hwf Hwo Hf' Hf). }
    exists f. split_and!; [done|done|done|done|].
    intros π' Hπ'.
    destruct HT as (τR & HR & HtR).
    destruct (PathOf_TypeAt _ _ Hπ') as [τ' Hτ'].
    destruct (coe_mres_proj M l (CMk i CF) τR τ π' (proj1 HM) Hcl HR HtR Hπ') as (iπ & Hiπ & Hres).
    assert (HT' : TyAt DD Θ (pos_extend ρ π') τ') by exact (coe_ty π' τ' Hτ').
    (* (1) *)
    destruct (proj2 (lem_ctor_out_pending t Θ G Ω e τ̂ Ω' Hv Hc pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ E0 HE0)
      π' Hπ') as (Hobs & HnN & _).
    (* (3): lem:vwf-decomp at [π'] on the chain-walk tree *)
    assert (Hdisj : (∃ g, VWF DD (Sp i) (pos_extend ρ π') iπ τ' g) ∨
                    cur_idx iπ ∉ written_at (Sp i) (pos_extend ρ π')).
    { destruct (proj1 (lem_vwf_decomp (Sp i) tr ρ (CMk i CF) τ f π' Hwf Hwo Htr Hctr Hπ')) as [Heq|Hdu].
      - (* case 1: [f↓π' = i_{π'}], unwritten by the post-append bound *)
        right. intros Hn.
        destruct (Hb π' Hπ') as (k & Hk & Hlt & _).
        assert (Hk' : root_at f π' = Some (cur_idx iπ)) by (unfold root_at; by rewrite Heq, Hiπ).
        rewrite Hk in Hk'. injection Hk' as ->. pose proof (Hlt _ Hn). lia.
      - (* case 2: the occurrence is a traversal from [i_{π'}] at [typeAt(τ, π')] *)
        left. destruct (lem_vwf_decomp_valid (Sp i) tr ρ (CMk i CF) τ f π' Htr Hdu)
          as (a & t' & c0 & τ0 & _ & _ & Hc0 & Hτ0 & Hvwf).
        rewrite Hiπ in Hc0. injection Hc0 as <-.
        rewrite (TypeAt_functional _ _ _ _ Hτ0 Hτ') in Hvwf. by eexists. }
    exists iπ, τ'. split_and!; try done.
    - (* (2) unique *)
      intros c Hc'. exact (MRes_functional _ _ _ _ (proj2 HM) Hc' Hres).
    - exact (FPlus_exists _ _ _ _ Hdisj).
    - intros F1 F2. exact (FPlus_functional _ _ _ _ _ _ Hwf Hwo).
    - (* [F⁺] is [Front] read at [S⁺] and [N'] *)
      intros F. split.
      + intros [Hvf|[Hn ->]].
        * exists iπ. split; [done|]. left. split; [done|]. by exists τ'.
        * exists iπ. split; [done|]. right. split; [|done]. right. split; [done|].
          intros (τ1 & c1 & _ & Hv1). exact (Hn (VWF_root_written _ _ _ _ _ Hv1)).
      + intros (c0 & Hc0 & Hcase).
        rewrite (MRes_functional _ _ _ _ (proj2 HM) Hc0 Hres) in Hcase. simpl in Hcase.
        destruct Hcase as [(_ & τ1 & HT1 & Hv1)|([HinN|(_ & Hno)] & ->)].
        * left. by rewrite (TyAt_functional _ _ _ HT1 HT') in Hv1.
        * by destruct (HnN HinN).
        * destruct Hdisj as [[g Hg]|Hn]; [|by right].
          destruct Hno. by exists τ', g.
    - (* F⁺_ε = f *)
      intros ->. rewrite proj_nil in Hiπ. injection Hiπ as <-.
      pose proof (TypeAt_nil_inv _ _ Hτ') as ->.
      split_and!; [done|done|by left|].
      intros F HF. exact (FPlus_functional _ _ _ _ _ _ Hwf Hwo HF (or_introl Hf)).
  Qed.

  (** ** lem:ctor-out-entry, source-facing

      With the TeX's freshness hypothesis [R.π[i] ∉ addrs S]; it is unused:
      swf:nursery derives it ([cfc_post], through [chain_walk_append]). *)
  Theorem lem_ctor_out_entry i CF :
    MRes DD Θ M l (CMk i CF) → MkAddr ρ i ∉ addrs St →
    ∃ f, VWF DD (Sp i) ρ (CMk i CF) τ f ∧ (∀ f', VWF DD (Sp i) ρ (CMk i CF) τ f' → f' = f) ∧
    MkAddr ρ i ∉ addrs St ∧ WLog (AllocPos DD Θ M) (Sp i) ∧
    ∀ π', PathOf DD τ π' → ∃ iπ τ',
      proj (CMk i CF) π' = Some iπ ∧ TypeAt DD τ π' τ' ∧ TyAt DD Θ (pos_extend ρ π') τ' ∧
      (* (1) lem:ctor-out-pending items 1, 2 *)
      ObsAt DD Θ (ac_A ΩJ') (pos_extend ρ π') (OLoc (MkLoc L (pos_extend ρ π'))) ∧
      MkLoc L (pos_extend ρ π') ∉ ac_N ΩJ' ∧
      (* (2) the resolution, unique *)
      MRes DD Θ M (MkLoc L (pos_extend ρ π')) iπ ∧ (∀ c, MRes DD Θ M (MkLoc L (pos_extend ρ π')) c → c = iπ) ∧
      (* (3) the proposition itself *)
      ((∃ g, VWF DD (Sp i) (pos_extend ρ π') iπ τ' g) ∨ cur_idx iπ ∉ written_at (Sp i) (pos_extend ρ π')) ∧
      (* F⁺: exists, unique, the TeX's reading, and Front read at S⁺ and N' *)
      (∃ F, FPlus DD (Sp i) (pos_extend ρ π') iπ τ' F) ∧
      (∀ F1 F2, FPlus DD (Sp i) (pos_extend ρ π') iπ τ' F1 → FPlus DD (Sp i) (pos_extend ρ π') iπ τ' F2 → F1 = F2) ∧
      (∀ F, FPlus DD (Sp i) (pos_extend ρ π') iπ τ' F ↔
              Front DD Θ (Sp i) M (ac_N ΩJ') (MkLoc L (pos_extend ρ π')) F) ∧
      (* F⁺_ε = f *)
      (π' = [] → iπ = CMk i CF ∧ τ' = τ ∧ FPlus DD (Sp i) ρ (CMk i CF) τ f ∧
         ∀ F, FPlus DD (Sp i) ρ (CMk i CF) τ F → F = f).
  Proof. intros Hcl _. exact (ctor_out_entry_core i CF Hcl). Qed.

  (** The same at the destination's resolution, exhibited and unique
      ([chain_walk_dest]). *)
  Theorem ctor_out_entry_exists :
    ∃ i CF, MRes DD Θ M l (CMk i CF) ∧ (∀ c, MRes DD Θ M l c → c = CMk i CF) ∧
      ∃ f, VWF DD (Sp i) ρ (CMk i CF) τ f ∧ (∀ f', VWF DD (Sp i) ρ (CMk i CF) τ f' → f' = f) ∧
      MkAddr ρ i ∉ addrs St ∧ WLog (AllocPos DD Θ M) (Sp i) ∧
      ∀ π', PathOf DD τ π' → ∃ iπ τ',
        proj (CMk i CF) π' = Some iπ ∧ TypeAt DD τ π' τ' ∧ TyAt DD Θ (pos_extend ρ π') τ' ∧
        (* (1) lem:ctor-out-pending items 1, 2 *)
        ObsAt DD Θ (ac_A ΩJ') (pos_extend ρ π') (OLoc (MkLoc L (pos_extend ρ π'))) ∧
        MkLoc L (pos_extend ρ π') ∉ ac_N ΩJ' ∧
        (* (2) the resolution, unique *)
        MRes DD Θ M (MkLoc L (pos_extend ρ π')) iπ ∧ (∀ c, MRes DD Θ M (MkLoc L (pos_extend ρ π')) c → c = iπ) ∧
        (* (3) the proposition itself *)
        ((∃ g, VWF DD (Sp i) (pos_extend ρ π') iπ τ' g) ∨ cur_idx iπ ∉ written_at (Sp i) (pos_extend ρ π')) ∧
        (* F⁺: exists, unique, the TeX's reading, and Front read at S⁺ and N' *)
        (∃ F, FPlus DD (Sp i) (pos_extend ρ π') iπ τ' F) ∧
        (∀ F1 F2, FPlus DD (Sp i) (pos_extend ρ π') iπ τ' F1 → FPlus DD (Sp i) (pos_extend ρ π') iπ τ' F2 → F1 = F2) ∧
        (∀ F, FPlus DD (Sp i) (pos_extend ρ π') iπ τ' F ↔
                Front DD Θ (Sp i) M (ac_N ΩJ') (MkLoc L (pos_extend ρ π')) F) ∧
        (* F⁺_ε = f *)
        (π' = [] → iπ = CMk i CF ∧ τ' = τ ∧ FPlus DD (Sp i) ρ (CMk i CF) τ f ∧
           ∀ F, FPlus DD (Sp i) ρ (CMk i CF) τ F → F = f).
  Proof.
    destruct (chain_walk_dest t Θ Ω Hv St M HM ltac:(apply Hswf) pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ HNJ)
      as (i & CF & Hcl & Hcuniq & _).
    exists i, CF. split_and!; [done|done|]. exact (ctor_out_entry_core i CF Hcl).
  Qed.

  (** The static/dynamic tie: an actual D-DataConstructor step at [K(l, v⃗)]
      at the root's [Θ] and [M] has as its store [S⁺] at the destination's
      resolution ([dc_step]), so the conclusion holds at the step's
      store. *)
  Theorem ctor_out_entry_step Ec vs Θ' S' M' r' :
    BasicStep DD FD Θ St M Ec (EData K l vs) Θ' S' M' r' →
    ∃ i CF, MRes DD Θ M l (CMk i CF) ∧ (∀ c, MRes DD Θ M l c → c = CMk i CF) ∧
      Θ' = Θ ∧ M' = M ∧ r' = EVal (VLoc l) ∧ S' = Sp i ∧
      ∃ f, VWF DD (Sp i) ρ (CMk i CF) τ f ∧ (∀ f', VWF DD (Sp i) ρ (CMk i CF) τ f' → f' = f) ∧
      MkAddr ρ i ∉ addrs St ∧ WLog (AllocPos DD Θ M) (Sp i) ∧
      ∀ π', PathOf DD τ π' → ∃ iπ τ',
        proj (CMk i CF) π' = Some iπ ∧ TypeAt DD τ π' τ' ∧ TyAt DD Θ (pos_extend ρ π') τ' ∧
        (* (1) lem:ctor-out-pending items 1, 2 *)
        ObsAt DD Θ (ac_A ΩJ') (pos_extend ρ π') (OLoc (MkLoc L (pos_extend ρ π'))) ∧
        MkLoc L (pos_extend ρ π') ∉ ac_N ΩJ' ∧
        (* (2) the resolution, unique *)
        MRes DD Θ M (MkLoc L (pos_extend ρ π')) iπ ∧ (∀ c, MRes DD Θ M (MkLoc L (pos_extend ρ π')) c → c = iπ) ∧
        (* (3) the proposition itself *)
        ((∃ g, VWF DD (Sp i) (pos_extend ρ π') iπ τ' g) ∨ cur_idx iπ ∉ written_at (Sp i) (pos_extend ρ π')) ∧
        (* F⁺: exists, unique, the TeX's reading, and Front read at S⁺ and N' *)
        (∃ F, FPlus DD (Sp i) (pos_extend ρ π') iπ τ' F) ∧
        (∀ F1 F2, FPlus DD (Sp i) (pos_extend ρ π') iπ τ' F1 → FPlus DD (Sp i) (pos_extend ρ π') iπ τ' F2 → F1 = F2) ∧
        (∀ F, FPlus DD (Sp i) (pos_extend ρ π') iπ τ' F ↔
                Front DD Θ (Sp i) M (ac_N ΩJ') (MkLoc L (pos_extend ρ π')) F) ∧
        (* F⁺_ε = f *)
        (π' = [] → iπ = CMk i CF ∧ τ' = τ ∧ FPlus DD (Sp i) ρ (CMk i CF) τ f ∧
           ∀ F, FPlus DD (Sp i) ρ (CMk i CF) τ F → F = f).
  Proof.
    intros Hst.
    destruct (chain_walk_dest t Θ Ω Hv St M HM ltac:(apply Hswf) pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ HNJ)
      as (i & CF & Hcl & Hcuniq & _).
    destruct (dc_step Θ St M Ec K l vs Θ' S' M' r' i CF HM Hcl Hst) as (-> & -> & -> & ->).
    exists i, CF. split_and!; [done|done|done|done|done|done|]. exact (ctor_out_entry_core i CF Hcl).
  Qed.
End coe.
