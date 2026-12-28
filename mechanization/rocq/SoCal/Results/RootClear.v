(** * lem:root-clear: the root-store bound at a constructor result

    The Rocq counterpart of Lean's [lem_root_clear]
    ([Results/RootClear.lean]).

    The setting is lem:parent-node-clear's ([Results.ParentNodeClear],
    section [pnc], which is lem:constructor-claim-below's [ccb]):
    lem:claim-descends's, read at the root input only, with a
    T-DataConstructor [J] of [t] at [pJ] whose [C], [A] (pointwise), [N] and
    [U] are the root's, at destination [L^{R.π}]; besides, [p > 0], stated
    as the rule reads it from the field types [τs] and
    [num_factored τs τ]. The destination's resolution [M(L^{R.π}) = ⟨i⟩CF]
    is exhibited (unique), and [S⁺ = S · (R.π[i], K)].

    The Θ paragraph: [J]'s [Θ_J] is never assumed equal to the root's. The
    destination's type and the rule's entry premise are read at the root's
    [Θ] through [cw_facts] (so [pnc_ty], [rs_entry]), which read [J]'s own
    premises through [cw_theta]'s agreement at [R].

    - [rcl_occ_app]: node occurrences compose along addresses.
    - [rcl_entry]: at [p > 0], [E = A(R.π) = L'^{R.π}_{p-1}] stands at
      [R.π], [E ∉ N], [E ∈ U], and the constructor's unique end [fc] over
      [S⁺] is both [Front E] and [EndOf E] ([rs_entry]).
    - [rcl_bound]: at every resolution [⟨i⟩CF] of the destination and every
      traversal over [S⁺] from it at a type of [R.π] ending at [f]:
      A. [i < f(ε)] (lem:vwf-forward, strict at [ε]: [vwf_curle]);
      B. a written [b ≥ f(ε)] of [S(R.π)] is covered (swf:claims-cover) by
         [L_u^{R.π₁} ∈ U] and [π₂] with [R.π₁.π₂ = R.π] and
         [M(L_u)(π₂) ≤ b < EndOf(L_u)(π₂)];
      C. [π₂ = ε]: swf:member-front at [E] ([rs_front_bound]) gives
         [EndOf(L_u)(ε) ≤ Front(E)(ε) = f(ε) ≤ b];
      D. [π₂ = π_a.(K',j') ≠ ε]: lem:deep-extent items 3 and 4 make [b] a
         read of [L_u]'s traversal at [π₂]; lem:read-address gives the use
         [N₀] at [π_a] and its factored child [N] for [j'], whose own root
         cell [t] stands at [R.π] and whose reads hold [b];
         lem:parent-node-clear ([pnc_bound]) at [N] puts [t]'s index at most
         [i < f(ε) ≤ b]; swf:cursor-cut at [E]'s boundary [EndOf E = f]
         with both paths [ε] gives [stamp t < stamp b], swf:node-order at
         [N] the reverse.
    - [lem_root_clear]: the destination's resolution, the chain walk's
      traversal over [S⁺] (its tree, [ChainTree]) and its unique end [f]
      exhibited, with [i < f(ε)] and every written index of [S(R.π)] below
      [f(ε)]; and the same at every resolution and every traversal over
      [S⁺] at a type of [R.π].

    Deviations. Step A reads [vwf_curle] (the root of lem:vwf-forward's
    strict conclusion) on the given traversal directly, not along the chain
    walk's self-recursive premises from [f_0 = tagNext(d_m)]. Step C reads
    [rs_entry] (which carries the TeX's [E ∉ N], [E ∈ U] and
    [Front E = f_p] through lem:vwf-fun (1), inside [entry_front_cases])
    and [rs_front_bound]. Not assumed: a written-index bound, a post-state
    invariant, restoration, frontier totality, lem:ancestor-clear. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Store Results.Store Syntax Envs Results.Envs Resolve
  Results.Resolve Traversal Results.Traversal Results.VWFMeta Results.ReadAddress Results.MaxStamp Deriv Typing
  Results.Typing Admission Alloc Results.Alloc StoreWF Flow Results.ChainWalk Results.ConstructorClaimBelow
  Results.DeepExtent Results.ReadySurvivor Results.ParentNodeClear.

(** ** Occurrences compose *)

Lemma rcl_occ_app t a b : occ t (a ++ b) = occ t a ≫= λ t', occ t' b.
Proof.
  revert t. induction a as [|j a IH]; intros [r kids]; simpl; [done|].
  destruct (kids !! j) as [k|]; simpl; [apply IH|done].
Qed.

(** ** The setting *)

Section rcl.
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
  (** [p > 0], as the rule reads it. *)
  Context (Hp : 0 < length τs - num_factored τs (lty_ty tJ)).

  Local Notation ρ := (loc_pos l).
  Local Notation L := (loc_atom l).
  Local Notation τ := (lty_ty tJ).
  Local Notation Sp i := (snoc St (MkAddr (loc_pos l) i) K).

  Lemma rcl_cr : CReal DD Θ St (tc_C G) M. Proof. apply Hswf. Qed.
  Lemma rcl_nur : Nursery DD Θ St M (ac_N Ω). Proof. apply Hswf. Qed.
  Lemma rcl_walk : ClaimsWalk DD Θ St M (ac_U Ω). Proof. apply Hswf. Qed.
  Lemma rcl_cover : ClaimsCover DD Θ St M (ac_U Ω). Proof. apply Hswf. Qed.
  Lemma rcl_order : NodeOrder DD Θ St M (ac_U Ω). Proof. apply Hswf. Qed.
  Lemma rcl_cut : CursorCut DD Θ St M (ac_N Ω) (ac_U Ω). Proof. apply Hswf. Qed.
  Lemma rcl_mf : MemberFront DD Θ St (ac_A Ω) M (ac_N Ω) (ac_U Ω). Proof. apply Hswf. Qed.

  (** The destination's type, at the root's [Θ]. *)
  Lemma rcl_ty : TyAt DD Θ ρ τ.
  Proof. exact (pnc_ty t Θ G Ω e τ̂ Ω' Hv Hc St M Hswf pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ HCJ HAJ HNJ HUJ). Qed.

  (** C's entry: [E = A(R.π)] at [p > 0]. *)
  Lemma rcl_entry i CF :
    MRes DD Θ M l (CMk i CF) →
    ∃ E fc, ObsAt DD Θ (ac_A Ω) ρ (OLoc E) ∧ loc_pos E = ρ ∧ VWF DD (Sp i) ρ (CMk i CF) τ fc ∧
      (∀ fc', VWF DD (Sp i) ρ (CMk i CF) τ fc' → fc' = fc) ∧ E ∉ ac_N Ω ∧ E ∈ ac_U Ω ∧
      Front DD Θ St M (ac_N Ω) E fc ∧ EndOf DD Θ St M E fc.
  Proof.
    intros Hcl.
    destruct (rs_entry t Θ G Ω e τ̂ Ω' Hv Hc St M HM rcl_cr rcl_nur rcl_walk pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ'
      HJ HCJ HAJ HNJ HUJ Hwf Hwl i CF Hcl) as (E & fc & HE & Hfc & Huniq & _ & Hpos).
    destruct (Hpos Hp) as (HEN & HEU & Hfr & cE & HcE & HvE).
    destruct (cw_facts t Θ G Ω e τ̂ Ω' Hv Hc St M rcl_nur pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ HCJ HAJ HNJ HUJ)
      as (_ & _ & _ & _ & _ & _ & _ & _ & _ & HAp & _).
    destruct (HAp Hp) as (a & _ & Ho).
    assert (HEpos : loc_pos E = ρ).
    { injection (Observe_functional _ _ _ _ _ HE Ho) as HEa. by rewrite HEa. }
    exists E, fc. split_and!; try done.
    - by apply Hfr.
    - exists cE, τ. rewrite HEpos. split_and!; [exact HcE|exact rcl_ty|exact HvE].
  Qed.

  (** ** The bound *)

  Theorem rcl_bound i CF τ' f :
    MRes DD Θ M l (CMk i CF) → TyAt DD Θ ρ τ' → VWF DD (Sp i) ρ (CMk i CF) τ' f →
    i < cur_idx f ∧ ∀ n, n ∈ written_at St ρ → n < cur_idx f.
  Proof.
    intros Hcl HT' Hf.
    assert (τ' = τ) as -> by exact (TyAt_functional _ _ _ HT' rcl_ty).
    (* A. [i < f(ε)] *)
    pose proof (proj2 (vwf_curle _ _ _ _ _ Hf)) as HA. simpl in HA.
    split; [exact HA|].
    intros n Hn. destruct (decide (n < cur_idx f)) as [|Hge]; [done|exfalso].
    pose proof (proj2 Hwl) as Hwo.
    (* the entry [E], whose frontier and end are [f] *)
    destruct (rcl_entry i CF Hcl) as (E & fc & HE & HEpos & _ & Huniq & HEN & HEU & HfrE & HendE).
    rewrite (Huniq f Hf) in Hge, HA.
    (* B. the covering member *)
    assert (Hal : AllocPos DD Θ M ρ) by (exists L, (CMk i CF); by rewrite cw_loc_eta).
    destruct (rcl_cover ρ n Hal Hn)
      as (lu & π' & τu & cu & ce & k1 & k2 & HU & HTu & Hπ' & Hρ & Hcu & Hce & Hk1 & Hk2 & Hk).
    destruct Hce as (cu' & τu' & Hcu' & HTu' & Hvu).
    rewrite (MRes_functional _ _ _ _ (proj2 HM) Hcu' Hcu), (TyAt_functional _ _ _ HTu' HTu) in Hvu.
    unfold Below in Hρ.
    destruct (decide (π' = [])) as [->|Hne].
    - (* C. [π₂ = ε]: swf:member-front at [E] *)
      rewrite pos_extend_nil in Hρ. rewrite root_at_nil in Hk2. injection Hk2 as <-.
      assert (HTu'' : TyAt DD Θ ρ τu) by (rewrite Hρ; exact HTu).
      assert (Hvu' : VWF DD St ρ cu τu ce) by (rewrite Hρ; exact Hvu).
      pose proof (rs_front_bound Θ Ω St M l rcl_mf E lu cu τu ce fc HE (eq_sym Hρ) HU Hcu HTu'' Hvu' HfrE). lia.
    - (* D. [π₂ ≠ ε]: [b] is a read of [L_u]'s traversal at [π₂] *)
      destruct (tree_of_VWF _ _ _ _ _ Hvu) as (tu & Htu & Hctu).
      destruct (lem_deep_extent St tu (loc_pos lu) cu τu ce π' Hwo Htu Hctu Hπ')
        as (i0 & e0 & Hi0 & He0 & _ & _ & H3 & H4).
      rewrite Hi0 in Hk1. injection Hk1 as <-. rewrite He0 in Hk2. injection Hk2 as <-.
      assert (Hrd : ReadAt tu (MkAddr ρ n) π').
      { rewrite Hρ. destruct (H3 n ltac:(lia) ltac:(lia)) as [->|?]; [apply H4; [done|lia]|done]. }
      destruct (exists_last Hne) as (πa & [K' j'] & ->).
      (* lem:read-address: the use [N₀] and its factored child [N] *)
      destruct (lem_read_address tu (MkAddr ρ n) πa K' j' [] Hrd)
        as (aN & tN0 & _ & HoN & _ & _ & _ & (tj & Htj & Hrj) & _ & _).
      assert (Hoj : occ tu (aN ++ [j' - 1]) = Some tj) by (rewrite rcl_occ_app, HoN; simpl; by rewrite Htj).
      pose proof (occ_valid St tu _ _ Htu Hoj) as Hvj.
      destruct Hrj as (a2 & t2 & HU2 & Ho2 & Hx).
      assert (Hxr : MkAddr ρ n ∈ reads tj) by (apply (ReadAt_reads _ _ []); by exists a2, t2).
      (* [N]'s own root cell stands at [R.π] *)
      pose proof (UseAt_pos St tj a2 [] t2 Hvj HU2 Ho2) as Hpos2. rewrite pos_extend_nil in Hpos2.
      change (vi_pos (vt_inst t2) = vi_pos (vt_inst tj)) in Hpos2.
      assert (Hjpos : vi_pos (vt_inst tj) = ρ).
      { unfold root_cell in Hx. injection Hx as Hx1 _. by rewrite <-Hpos2, <-Hx1. }
      (* lem:parent-node-clear at [N] *)
      pose proof (pnc_bound t Θ G Ω e τ̂ Ω' Hv Hcc Hc St M Lb Rb Hwf Hwl Hsort HM Hswf Hsb Hout pJ τs Ls Ls' ΘJ GJ ΩJ
        K l args tJ ΩJ' HJ HCJ HAJ HNJ HUJ E0 HE0 lu (πa ++ [MkKey K' j']) i CF cu τu tu ce (aN ++ [j' - 1]) tj
        HU (eq_sym Hρ) Hne Hcl Hcu HTu Htu Hctu Hoj Hjpos) as Hti.
      (* swf:node-order at [N] *)
      assert (Hne' : MkAddr ρ n ≠ MkAddr (vi_pos (vt_inst tj)) (vi_i (vt_inst tj))) by (intros [= Hni]; lia).
      destruct (rcl_order lu cu τu ce tu tj HU Hcu HTu Htu Hctu (occ_subtrees _ _ _ Hoj) _ Hxr Hne')
        as (n0 & n1 & Hn0 & Hn1 & Hlt).
      rewrite Hjpos in Hn0.
      pose proof (Stamp_written _ _ _ Hn0) as Htw. simpl in Htw.
      (* swf:cursor-cut at [E]'s boundary [EndOf E = f], both paths [ε] *)
      pose proof (rcl_cut E fc τ [] [] (cur_idx fc) (cur_idx fc) (vi_i (vt_inst tj)) n) as Hcut.
      unfold Below in Hcut. rewrite app_nil_l, HEpos, pos_extend_nil in Hcut.
      destruct (Hcut ltac:(by apply elem_of_union_r) ltac:(right; by split) rcl_ty ltac:(apply PathOf_nil)
        ltac:(apply PathOf_nil) (root_at_nil _) (root_at_nil _) Htw ltac:(lia) Hn ltac:(lia))
        as (m1 & m2 & Hm1 & Hm2 & H12).
      rewrite (Stamp_unique _ _ _ _ Hwo Hm1 Hn0), (Stamp_unique _ _ _ _ Hwo Hm2 Hn1) in H12. lia.
  Qed.

  (** ** lem:root-clear, with its witnesses *)

  (** The destination's resolution [⟨i⟩CF] (unique), lem:chain-walk's
      traversal over [S⁺] from it at [τ] with its tree, and its unique end
      [f]: step A, [i < f(ε)], and every written index of the original
      [S(R.π)] below [f(ε)]. The same holds at every resolution and every
      traversal over [S⁺] at a type of [R.π]. *)
  Theorem lem_root_clear :
    (∃ i CF f tr, MRes DD Θ M l (CMk i CF) ∧ (∀ c, MRes DD Θ M l c → c = CMk i CF) ∧
       VWF DD (Sp i) ρ (CMk i CF) τ f ∧ (∀ f', VWF DD (Sp i) ρ (CMk i CF) τ f' → f' = f) ∧
       Valid DD (Sp i) tr ∧ vconcl tr = VJ ρ (CMk i CF) τ f ∧ ChainTree DD Θ M St ρ i CF τ K τs L Ls Ls' tr ∧
       i < cur_idx f ∧ ∀ n, n ∈ written_at St ρ → n < cur_idx f) ∧
    ∀ i CF τ' f, MRes DD Θ M l (CMk i CF) → TyAt DD Θ ρ τ' → VWF DD (Sp i) ρ (CMk i CF) τ' f →
      i < cur_idx f ∧ ∀ n, n ∈ written_at St ρ → n < cur_idx f.
  Proof.
    split; [|exact rcl_bound].
    destruct (chain_walk_dest t Θ Ω Hv St M HM rcl_nur pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ HNJ)
      as (i & CF & Hcl & Hcuniq & _).
    destruct (lem_chain_walk t Θ G Ω e τ̂ Ω' Hv Hc St M HM rcl_cr rcl_nur rcl_walk pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ
      ΩJ' HJ HCJ HAJ HNJ HUJ i CF Hwl Hcl) as (_ & _ & _ & _ & _ & _ & f & tr & Hf & Htr & Hctr & _ & Hct).
    destruct (rcl_entry i CF Hcl) as (E & fc & _ & _ & _ & Huniq & _).
    destruct (rcl_bound i CF τ f Hcl rcl_ty Hf) as [HA HB].
    exists i, CF, f, tr. split_and!; try done.
    intros f' Hf'. by rewrite (Huniq f' Hf'), (Huniq f Hf).
  Qed.
End rcl.
