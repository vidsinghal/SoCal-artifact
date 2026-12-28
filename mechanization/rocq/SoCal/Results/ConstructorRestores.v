(** * lem:constructor-restores: constructor output-family properties

    The Rocq counterpart of Lean's [lem_constructor_restores]
    ([Results/ConstructorRestores.lean]).

    The setting is lem:constructor-claim-below's ([Results.ConstructorClaimBelow],
    section [ccb], copied): lem:claim-descends's, read at the root input
    only, with a T-DataConstructor [J] of [t] at [pJ] whose [C], [A]
    (pointwise), [N] and [U] are the root's, at destination [L^{R.π}] with
    [τ = typeAt(τ_R, π)]. [M(L^{R.π}) = ⟨i⟩CF], [S⁺ = S · (R.π[i], K)]
    ([Sp i]), [f] is lem:chain-walk's result cursor over [S⁺],
    [i_{π'} = ⟨i⟩CF↓π'], and [F⁺_{π'}] is [CtorOutEntry]'s relation
    [FPlus DD S⁺ (R.π.π') i_{π'} τ' F]. [J]'s outputs are [ac_A ΩJ'],
    [ac_N ΩJ'], [ac_U ΩJ'] (the rule at [J]'s own [Θ_J], never assumed equal
    to the root's).

    Exports.
    - [constructor_restores_core i CF]: at the destination's resolution,
      with no freshness hypothesis: [f] exhibited and unique; at every path
      [π'] of [τ], with [i_{π'}] and [τ' = typeAt(τ, π')] exhibited ([τ']
      typed at [R.π.π'] by the root's [Θ]):
      (1) [A'] observes [L] at [R.π.π'] and [L^{R.π.π'} ∉ N'];
      (2) [M] resolves [L^{R.π.π'}] to [i_{π'}]; a traversal over [S⁺] from
          [i_{π'}] at [τ'] exists or [i_{π'}]'s root cell is unwritten in
          [S⁺]; [F⁺_{π'}] exists; at [π' = ε], [i_ε = ⟨i⟩CF], [τ' = τ] and
          every [F⁺_ε] is [f];
      (3) at [π' ≠ ε], no member of [N'] on any atom stands at [R.π.π'];
      (4) at [π' ≠ ε], every [L_u^{R.π.π'} ∈ U'] has [M(L_u) = c_u], a
          traversal over [S⁺] from [c_u] at [τ'] with unique end [e_u],
          [EndOf(L_u) = e_u] over [S], and at every [π_e] of [τ'],
          [e_u(π_e) ≤ i_{π'}(π_e)] and [e_u(π_e) ≤ F(π_e)] for every [F⁺_{π'}]
          [F], every index defined.
    - [lem_constructor_restores i CF]: source-facing, with the TeX's
      [R.π[i] ∉ addrs S]; it is unused (swf:nursery derives it).
    - [constructor_restores_exists]: the same at the destination's
      resolution, exhibited and unique ([chain_walk_dest]).
    - [constructor_restores_step]: at an actual D-DataConstructor step
      [K(l, v⃗)] at the root's [Θ] and [M], its store is [S⁺] at the same [i]
      ([dc_step]), so the conclusion holds at the step's store.

    Route (the TeX's assembly). (1) and (3) are lem:ctor-out-pending
    ([lem_ctor_out_pending], store free), (1) and (2) read through
    lem:ctor-out-entry ([ctor_out_entry_core]: items 2 and 3 and the
    closing [F⁺_ε = f]); (4) is lem:ctor-out-consumable
    ([ctor_out_consumable_core]), whose [π' = [κ]] makes [i_{π'} = i_κ]
    (projection functional) and [τ' = τ_κ] ([TypeAt_functional] at the same
    path); the traversal over [S⁺] is the transported claims-walk tree. The
    universal forms ([f], [e_u] unique; every [F⁺]) follow from uniqueness
    after existence.

    Deviations. [FPlus] takes [DD] explicitly ([CtorOutEntry]'s
    definition). (2)'s disjunction is the one item awf:entry-written asks
    for at these positions; it is stated, not asserted as that item of the
    output components. (4)'s [e_u] is the cursor lem:ctor-out-consumable
    names (the traversal's end over [S⁺], [EndOf] over [S]); writing it as
    the output [EndOf(L_u)] over [S⁺] is left to a consumer that has
    established swf:claims-walk at [U'] and [S⁺].

    Section hypotheses: every one is passed to the lemmas assembled; read
    here directly only [Hv], [HM], [Hswf] (swf:nursery), [HJ] and [HNJ],
    for [chain_walk_dest], and [HM] for [dc_step]. Not assumed: restoration, AllocWF or
    StoreWF of the output components or of [S⁺], preservation, frontier
    totality, a decision of traversal existence or of read existence,
    default projections or indices, [Θ_J = Θ]. Field types only through
    [TyAt_functional] / [TypeAt_functional] at the same position. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Store Results.Store Syntax Envs Results.Envs Resolve
  Results.Resolve Traversal Results.Traversal Results.VWFMeta Deriv Typing Dynamic Results.Typing Admission Alloc
  Results.Alloc StoreWF Results.StoreWF Results.ChainWalk Results.DCStep Results.CtorOutPending Results.CtorOutEntry
  Results.CtorOutConsumable.

Section cr.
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

  (** ** The core, with no freshness hypothesis *)

  Theorem constructor_restores_core i CF :
    MRes DD Θ M l (CMk i CF) →
    ∃ f, VWF DD (Sp i) ρ (CMk i CF) τ f ∧ (∀ f', VWF DD (Sp i) ρ (CMk i CF) τ f' → f' = f) ∧
    ∀ π', PathOf DD τ π' → ∃ iπ τ', proj (CMk i CF) π' = Some iπ ∧ TypeAt DD τ π' τ' ∧ TyAt DD Θ (pos_extend ρ π') τ' ∧
      (* 1 *) ObsAt DD Θ (ac_A ΩJ') (pos_extend ρ π') (OLoc (MkLoc L (pos_extend ρ π'))) ∧
              MkLoc L (pos_extend ρ π') ∉ ac_N ΩJ' ∧
      (* 2 *) MRes DD Θ M (MkLoc L (pos_extend ρ π')) iπ ∧
              ((∃ g, VWF DD (Sp i) (pos_extend ρ π') iπ τ' g) ∨ cur_idx iπ ∉ written_at (Sp i) (pos_extend ρ π')) ∧
              (∃ F, FPlus DD (Sp i) (pos_extend ρ π') iπ τ' F) ∧
              (π' = [] → iπ = CMk i CF ∧ τ' = τ ∧ ∀ F, FPlus DD (Sp i) ρ (CMk i CF) τ F → F = f) ∧
      (* 3 *) (π' ≠ [] → ∀ x, x ∈ ac_N ΩJ' → loc_pos x ≠ pos_extend ρ π') ∧
      (* 4 *) (π' ≠ [] → ∀ Lu, MkLoc Lu (pos_extend ρ π') ∈ ac_U ΩJ' →
         ∃ cu eu, MRes DD Θ M (MkLoc Lu (pos_extend ρ π')) cu ∧ VWF DD (Sp i) (pos_extend ρ π') cu τ' eu ∧
           (∀ e', VWF DD (Sp i) (pos_extend ρ π') cu τ' e' → e' = eu) ∧
           EndOf DD Θ St M (MkLoc Lu (pos_extend ρ π')) eu ∧
           ∀ πe, PathOf DD τ' πe → ∃ a b, root_at eu πe = Some a ∧ root_at iπ πe = Some b ∧ a ≤ b ∧
             ∀ F, FPlus DD (Sp i) (pos_extend ρ π') iπ τ' F → ∃ c, root_at F πe = Some c ∧ a ≤ c).
  Proof.
    intros Hcl.
    (* lem:ctor-out-entry: [f], and items 1–2 at every path *)
    destruct (ctor_out_entry_core t Θ G Ω e τ̂ Ω' Hv Hcc Hc St M Lb Rb Hwf Hwl Hsort HM Hswf Hsb Hout pJ τs Ls Ls' ΘJ GJ
      ΩJ K l args tJ ΩJ' HJ HCJ HAJ HNJ HUJ E0 HE0 i CF Hcl) as (f & Hf & Hfuniq & _ & _ & Hall).
    exists f. split_and!; [exact Hf|exact Hfuniq|].
    intros π' Hπ'.
    destruct (Hall π' Hπ')
      as (iπ & τ' & Hiπ & Hτ' & HT' & Hobs & HnN & Hres & _ & Hdisj & HFex & _ & _ & Hnil).
    (* lem:ctor-out-pending item 3 *)
    destruct (proj2 (lem_ctor_out_pending t Θ G Ω e τ̂ Ω' Hv Hc pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ E0 HE0) π' Hπ')
      as (_ & _ & H3).
    exists iπ, τ'. split_and!; [exact Hiπ|exact Hτ'|exact HT'|exact Hobs|exact HnN|exact Hres|exact Hdisj|exact HFex
      | |exact H3|].
    - (* [F⁺_ε = f] *)
      intros Heq. destruct (Hnil Heq) as (H1 & H2 & _ & H4). split_and!; [exact H1|exact H2|exact H4].
    - (* 4: lem:ctor-out-consumable, its [π' = [κ]] *)
      intros Hne Lu HU'.
      destruct (ctor_out_consumable_core t Θ G Ω e τ̂ Ω' Hv Hcc Hc St M Lb Rb Hwf Hwl Hsort HM Hswf Hsb Hout pJ τs Ls
        Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ HCJ HAJ HNJ HUJ E0 HE0 i CF π' Lu Hcl Hπ' Hne HU')
        as (_ & κ & K2 & jj & τs2 & τκ & cu & eu & tu & iκ & -> & _ & _ & _ & _ & HTyκ & _ & Hcu & _ & Hvt' & Hct & Heu
          & _ & Heuniq & Hiκ & _ & Hb).
      rewrite Hiπ in Hiκ. injection Hiκ as <-.
      pose proof (TypeAt_functional _ _ _ _ Hτ' HTyκ) as ->.
      pose proof (VWF_of_tree _ tu Hvt') as Hvu. rewrite Hct in Hvu. simpl in Hvu.
      exists cu, eu. split_and!; [exact Hcu|exact Hvu|exact Heuniq|exact Heu|exact Hb].
  Qed.

  (** ** lem:constructor-restores, source-facing

      With the TeX's freshness hypothesis [R.π[i] ∉ addrs S]; it is unused:
      swf:nursery derives it. *)
  Theorem lem_constructor_restores i CF :
    MRes DD Θ M l (CMk i CF) → MkAddr ρ i ∉ addrs St →
    ∃ f, VWF DD (Sp i) ρ (CMk i CF) τ f ∧ (∀ f', VWF DD (Sp i) ρ (CMk i CF) τ f' → f' = f) ∧
    ∀ π', PathOf DD τ π' → ∃ iπ τ', proj (CMk i CF) π' = Some iπ ∧ TypeAt DD τ π' τ' ∧ TyAt DD Θ (pos_extend ρ π') τ' ∧
      (* 1 *) ObsAt DD Θ (ac_A ΩJ') (pos_extend ρ π') (OLoc (MkLoc L (pos_extend ρ π'))) ∧
              MkLoc L (pos_extend ρ π') ∉ ac_N ΩJ' ∧
      (* 2 *) MRes DD Θ M (MkLoc L (pos_extend ρ π')) iπ ∧
              ((∃ g, VWF DD (Sp i) (pos_extend ρ π') iπ τ' g) ∨ cur_idx iπ ∉ written_at (Sp i) (pos_extend ρ π')) ∧
              (∃ F, FPlus DD (Sp i) (pos_extend ρ π') iπ τ' F) ∧
              (π' = [] → iπ = CMk i CF ∧ τ' = τ ∧ ∀ F, FPlus DD (Sp i) ρ (CMk i CF) τ F → F = f) ∧
      (* 3 *) (π' ≠ [] → ∀ x, x ∈ ac_N ΩJ' → loc_pos x ≠ pos_extend ρ π') ∧
      (* 4 *) (π' ≠ [] → ∀ Lu, MkLoc Lu (pos_extend ρ π') ∈ ac_U ΩJ' →
         ∃ cu eu, MRes DD Θ M (MkLoc Lu (pos_extend ρ π')) cu ∧ VWF DD (Sp i) (pos_extend ρ π') cu τ' eu ∧
           (∀ e', VWF DD (Sp i) (pos_extend ρ π') cu τ' e' → e' = eu) ∧
           EndOf DD Θ St M (MkLoc Lu (pos_extend ρ π')) eu ∧
           ∀ πe, PathOf DD τ' πe → ∃ a b, root_at eu πe = Some a ∧ root_at iπ πe = Some b ∧ a ≤ b ∧
             ∀ F, FPlus DD (Sp i) (pos_extend ρ π') iπ τ' F → ∃ c, root_at F πe = Some c ∧ a ≤ c).
  Proof. intros Hcl _. exact (constructor_restores_core i CF Hcl). Qed.

  (** The same at the destination's resolution, exhibited and unique
      ([chain_walk_dest]). *)
  Theorem constructor_restores_exists :
    ∃ i CF, MRes DD Θ M l (CMk i CF) ∧ (∀ c, MRes DD Θ M l c → c = CMk i CF) ∧
    ∃ f, VWF DD (Sp i) ρ (CMk i CF) τ f ∧ (∀ f', VWF DD (Sp i) ρ (CMk i CF) τ f' → f' = f) ∧
    ∀ π', PathOf DD τ π' → ∃ iπ τ', proj (CMk i CF) π' = Some iπ ∧ TypeAt DD τ π' τ' ∧ TyAt DD Θ (pos_extend ρ π') τ' ∧
      (* 1 *) ObsAt DD Θ (ac_A ΩJ') (pos_extend ρ π') (OLoc (MkLoc L (pos_extend ρ π'))) ∧
              MkLoc L (pos_extend ρ π') ∉ ac_N ΩJ' ∧
      (* 2 *) MRes DD Θ M (MkLoc L (pos_extend ρ π')) iπ ∧
              ((∃ g, VWF DD (Sp i) (pos_extend ρ π') iπ τ' g) ∨ cur_idx iπ ∉ written_at (Sp i) (pos_extend ρ π')) ∧
              (∃ F, FPlus DD (Sp i) (pos_extend ρ π') iπ τ' F) ∧
              (π' = [] → iπ = CMk i CF ∧ τ' = τ ∧ ∀ F, FPlus DD (Sp i) ρ (CMk i CF) τ F → F = f) ∧
      (* 3 *) (π' ≠ [] → ∀ x, x ∈ ac_N ΩJ' → loc_pos x ≠ pos_extend ρ π') ∧
      (* 4 *) (π' ≠ [] → ∀ Lu, MkLoc Lu (pos_extend ρ π') ∈ ac_U ΩJ' →
         ∃ cu eu, MRes DD Θ M (MkLoc Lu (pos_extend ρ π')) cu ∧ VWF DD (Sp i) (pos_extend ρ π') cu τ' eu ∧
           (∀ e', VWF DD (Sp i) (pos_extend ρ π') cu τ' e' → e' = eu) ∧
           EndOf DD Θ St M (MkLoc Lu (pos_extend ρ π')) eu ∧
           ∀ πe, PathOf DD τ' πe → ∃ a b, root_at eu πe = Some a ∧ root_at iπ πe = Some b ∧ a ≤ b ∧
             ∀ F, FPlus DD (Sp i) (pos_extend ρ π') iπ τ' F → ∃ c, root_at F πe = Some c ∧ a ≤ c).
  Proof.
    destruct (chain_walk_dest t Θ Ω Hv St M HM ltac:(apply Hswf) pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ HNJ)
      as (i & CF & Hcl & Hcuniq & _).
    exists i, CF. split; [done|]. split; [done|]. exact (constructor_restores_core i CF Hcl).
  Qed.

  (** The static/dynamic tie: an actual D-DataConstructor step at [K(l, v⃗)]
      at the root's [Θ] and [M] has as its store [S⁺] at the destination's
      resolution ([dc_step]), so the conclusion holds at the step's
      store. *)
  Theorem constructor_restores_step Ec vs Θ' S' M' r' :
    BasicStep DD FD Θ St M Ec (EData K l vs) Θ' S' M' r' →
    ∃ i CF, MRes DD Θ M l (CMk i CF) ∧ (∀ c, MRes DD Θ M l c → c = CMk i CF) ∧
    Θ' = Θ ∧ M' = M ∧ r' = EVal (VLoc l) ∧ S' = Sp i ∧
    ∃ f, VWF DD (Sp i) ρ (CMk i CF) τ f ∧ (∀ f', VWF DD (Sp i) ρ (CMk i CF) τ f' → f' = f) ∧
    ∀ π', PathOf DD τ π' → ∃ iπ τ', proj (CMk i CF) π' = Some iπ ∧ TypeAt DD τ π' τ' ∧ TyAt DD Θ (pos_extend ρ π') τ' ∧
      (* 1 *) ObsAt DD Θ (ac_A ΩJ') (pos_extend ρ π') (OLoc (MkLoc L (pos_extend ρ π'))) ∧
              MkLoc L (pos_extend ρ π') ∉ ac_N ΩJ' ∧
      (* 2 *) MRes DD Θ M (MkLoc L (pos_extend ρ π')) iπ ∧
              ((∃ g, VWF DD (Sp i) (pos_extend ρ π') iπ τ' g) ∨ cur_idx iπ ∉ written_at (Sp i) (pos_extend ρ π')) ∧
              (∃ F, FPlus DD (Sp i) (pos_extend ρ π') iπ τ' F) ∧
              (π' = [] → iπ = CMk i CF ∧ τ' = τ ∧ ∀ F, FPlus DD (Sp i) ρ (CMk i CF) τ F → F = f) ∧
      (* 3 *) (π' ≠ [] → ∀ x, x ∈ ac_N ΩJ' → loc_pos x ≠ pos_extend ρ π') ∧
      (* 4 *) (π' ≠ [] → ∀ Lu, MkLoc Lu (pos_extend ρ π') ∈ ac_U ΩJ' →
         ∃ cu eu, MRes DD Θ M (MkLoc Lu (pos_extend ρ π')) cu ∧ VWF DD (Sp i) (pos_extend ρ π') cu τ' eu ∧
           (∀ e', VWF DD (Sp i) (pos_extend ρ π') cu τ' e' → e' = eu) ∧
           EndOf DD Θ St M (MkLoc Lu (pos_extend ρ π')) eu ∧
           ∀ πe, PathOf DD τ' πe → ∃ a b, root_at eu πe = Some a ∧ root_at iπ πe = Some b ∧ a ≤ b ∧
             ∀ F, FPlus DD (Sp i) (pos_extend ρ π') iπ τ' F → ∃ c, root_at F πe = Some c ∧ a ≤ c).
  Proof.
    intros Hst.
    destruct (chain_walk_dest t Θ Ω Hv St M HM ltac:(apply Hswf) pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ HNJ)
      as (i & CF & Hcl & Hcuniq & _).
    destruct (dc_step Θ St M Ec K l vs Θ' S' M' r' i CF HM Hcl Hst) as (-> & -> & -> & ->).
    exists i, CF. do 6 (split; [done|]). exact (constructor_restores_core i CF Hcl).
  Qed.
End cr.
