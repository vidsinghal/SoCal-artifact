(** * lem:parent-node-clear: the parent traversal-node bound

    The Rocq counterpart of Lean's [lem_parent_node_clear]
    ([Results/ParentNodeClear.lean]).

    The setting is lem:constructor-claim-below's ([Results.ConstructorClaimBelow],
    section [ccb]): lem:claim-descends's, read at the root input only, with a
    T-DataConstructor [J] of [t] at [pJ] whose [C], [A] (pointwise), [N] and
    [U] are the root's, at destination [L^{R.π}]. The destination's
    resolution [M(L^{R.π}) = ⟨i⟩CF] is exhibited (swf:nursery at [J]'s own
    [L^{R.π} ∈ N], [chain_walk_dest]), and the bound is stated at every
    resolution. [J]'s [Θ_J] is never assumed equal to the root's: the
    destination's type is read at the root's [Θ] through [cw_facts], which
    reads [J]'s own premise through [cw_theta]'s agreement at [R].

    - [pnc_occ_UseAt]: every node occurrence of a traversal tree is a use at
      some read path (def:readdepth); the converse of [UseAt_occ], and
      Lean's [VWF.SubDeriv.useAt].
    - [pnc_bound]: for a consumable [L_u^{R.π₁} ∈ U] with [π₁] a proper
      prefix of [π] ([R.π₁.π₂ = R.π], [π₂ ≠ ε]), at every valid traversal
      tree from [M(L_u)] at its position's type and every node occurrence of
      it whose own root cell [t] stands at [R.π], [t]'s index is at most
      [i]. The occurrence is an actual node of the tree ([occ]), and [t] is
      its own root cell, not an arbitrary read of the interval. The proof
      is the source's:
      A. lem:claim-descends at the destination, on the branch through [In(J)]
         ([ccb_branch]): [E = A(R.π₀) ∈ N] with [M(E)↓(K,j) = M(L_z^{R.π})],
         whose root index is at most [i] (the indices decrease from the
         destination's along the sequence);
      B. the occurrence's read path is [π₂ = π_a.(K,j)] ([UseAt_pos],
         positions being injective in paths); lem:read-address gives the use
         [N₀] at [π_a], whose read set contains [t] and whose own root cell
         [s] stands at [R.π₀];
      C. awf:above-mark at [E] puts [s] below [M(E)(ε)]; swf:cursor-cut at
         [E]'s own boundary [M(E)] (def:memberboundary, [E ∈ N]) with
         [π₁' = ε], [π₂' = (K,j)] gives [stamp(s) < stamp(t)];
         swf:node-order at [N₀] gives the reverse.
    - [lem_parent_node_clear]: the destination's resolution and [L_u]'s
      resolution, type and traversal tree over the original store
      exhibited, and [pnc_bound] at every witness ([tu] is unique by
      lem:vwf-fun (1), resolution being functional; the statement does not
      need it).

    Not assumed: lem:ancestor-clear (Lean's [ancestor_entry] is used there
    only at one key, which is lem:claim-descends's closing conclusion), the
    readiness results, constraint acyclicity, preservation. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Store Results.Store Syntax Envs Results.Envs Resolve
  Results.Resolve Traversal Results.Traversal Results.VWFMeta Results.ReadAddress Results.MaxStamp Deriv Typing
  Results.Typing Admission Alloc Results.Alloc StoreWF Flow Results.ClaimDescends Results.ClaimDescendsFull
  Results.ChainWalk Results.ConstructorClaimBelow.

(** ** Occurrences and their reads *)

(** Every occurrence address is a use at some read path: a child below
    [vi_m] is a factored premise, any other a self-recursive one. *)
Lemma pnc_occ_UseAt t a t' : occ t a = Some t' → ∃ π, UseAt t a π.
Proof.
  revert t t'. induction a as [|j a IH]; intros [r kids] t' Ho.
  - exists []. apply UA_root.
  - rewrite occ_node in Ho. destruct (kids !! j) as [k|] eqn:Hk; simpl in Ho; [|done].
    destruct (IH k t' Ho) as (π & Hπ).
    destruct (decide (j < vi_m r)) as [Hj|Hj].
    + exists (MkKey (vi_con r) (S j) :: π). eapply UA_fac; [exact Hj|exact Hk|exact Hπ].
    + exists π. eapply UA_self; [lia|exact Hk|exact Hπ].
Qed.

(** A valid node's own root cell is written: its tag premise reads it. *)
Lemma pnc_root_stamp {DD} St t :
  Valid DD St t → ∃ n, Stamp St (MkAddr (vi_pos (vt_inst t)) (vi_i (vt_inst t))) n.
Proof.
  destruct t as [r kids]. intros Hv. apply Valid_inv in Hv as (Hok & _ & _).
  destruct (io_tag _ _ _ Hok) as (_ & n & Hn). exists n, (vi_con r). exact Hn.
Qed.

Lemma pnc_extend_inj ρ π1 π2 : pos_extend ρ π1 = pos_extend ρ π2 → π1 = π2.
Proof. unfold pos_extend. intros [= H]. exact (app_inv_head _ _ _ H). Qed.

Lemma pnc_extend_ne ρ κ : pos_extend ρ [κ] ≠ ρ.
Proof.
  destruct ρ as [R π]. unfold pos_extend. simpl. intros [= H].
  apply (f_equal length) in H. rewrite length_app in H. simpl in H. lia.
Qed.

(** A T-DataConstructor node with its rule's conditions is a [DestAt]. *)
Lemma pnc_destat {DD} t c τs Ls Ls' Θc G Ω K d args tc Ω' :
  label_at t c = Some (MkTLabel (RData τs Ls Ls') (JExp (MkEJ Θc G Ω (EData K d args) tc Ω'))) →
  Rule_Data DD τs Ls Ls' (MkEJ Θc G Ω (EData K d args) tc Ω') → DestAt (DD := DD) t c d.
Proof.
  destruct G as [Γc Σc Cc], Ω as [Ac Nc Uc], Ω' as [Ac' Nc' Uc']. intros Hl Hr.
  do 16 eexists. split; [exact Hl|exact Hr].
Qed.

(** ** The setting *)

Section pnc.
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

  Lemma pnc_nur : Nursery DD Θ St M (ac_N Ω). Proof. apply Hswf. Qed.
  Lemma pnc_walk : ClaimsWalk DD Θ St M (ac_U Ω). Proof. apply Hswf. Qed.
  Lemma pnc_awf : AllocWF DD Θ St M (ac_A Ω) (ac_N Ω). Proof. apply Hswf. Qed.
  Lemma pnc_order : NodeOrder DD Θ St M (ac_U Ω). Proof. apply Hswf. Qed.
  Lemma pnc_cut : CursorCut DD Θ St M (ac_N Ω) (ac_U Ω). Proof. apply Hswf. Qed.

  (** [J] is a [DestAt] at its own destination, which is pending at the
      root input. *)
  Lemma pnc_dest : DestAt (DD := DD) t pJ l.
  Proof.
    exact (pnc_destat t pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ
      (ccb_rule t Hv pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ)).
  Qed.

  Lemma pnc_lN : l ∈ ac_N Ω.
  Proof. exact (ccb_lN t Θ G Ω e τ̂ Ω' Hv Hc St M Hswf pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ HCJ HAJ HNJ HUJ). Qed.

  (** The destination's type, at the root's [Θ] ([cw_theta]'s agreement at
      [R], through [cw_facts]). *)
  Lemma pnc_ty : TyAt DD Θ ρ (lty_ty tJ).
  Proof.
    destruct (ccb_facts t Θ G Ω e τ̂ Ω' Hv Hc St M Hswf pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ HCJ HAJ HNJ HUJ)
      as (_ & HTr & _).
    exact HTr.
  Qed.

  (** ** The bound *)

  Theorem pnc_bound lu π2 i CF cu τu tu eu a tN :
    lu ∈ ac_U Ω → pos_extend (loc_pos lu) π2 = ρ → π2 ≠ [] →
    MRes DD Θ M l (CMk i CF) → MRes DD Θ M lu cu → TyAt DD Θ (loc_pos lu) τu → Valid DD St tu →
    vconcl tu = VJ (loc_pos lu) cu τu eu → occ tu a = Some tN → vi_pos (vt_inst tN) = ρ →
    vi_i (vt_inst tN) ≤ i.
  Proof.
    intros HU Hπ2 Hne Hcl Hcu Hτu Htu Hctu Ho HtNpos.
    destruct (decide (vi_i (vt_inst tN) ≤ i)) as [|Hgt]; [done|exfalso].
    pose proof (proj2 Hwl) as Hwo.
    (* [π₂ = π_a.(K',j')], the parent position [ρ₀ = R.π₁.π_a] *)
    destruct (exists_last Hne) as (πa & κ & ->).
    remember (pos_extend (loc_pos lu) πa) as ρ0 eqn:Hρ0.
    assert (Hρ : pos_extend ρ0 [κ] = ρ) by (rewrite Hρ0, pos_extend_app; exact Hπ2).
    (* A. the pending entry above the destination *)
    destruct (ccb_branch t Θ G Ω e τ̂ Ω' Hv Hcc Hc pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ) as (Sb & HS & _ & HJS).
    assert (Hd : DestAt (DD := DD) t pJ (MkLoc L (pos_extend ρ0 [κ]))) by (rewrite Hρ, cw_loc_eta; exact pnc_dest).
    assert (HlN : MkLoc L (pos_extend ρ0 [κ]) ∈ ac_N Ω) by (rewrite Hρ, cw_loc_eta; exact pnc_lN).
    assert (HR : pos_region ρ0 = pos_region ρ) by (rewrite <-Hρ; reflexivity).
    assert (HE0' : Observe DD Θ (ac_A Ω) (pos_region ρ0) [] (OLoc E0)) by (rewrite HR; exact HE0).
    destruct (lem_claim_descends DD FD t Θ G Ω e τ̂ Ω' St M Lb Rb Sb ρ0 κ E0 L pJ Hwf Hwl Hv Hcc Hc Hsort HM Hswf Hsb
      Hout HE0' Hd HlN HS HJS) as (n & ls & ks & cz & Hds & E & HE & HEN & (cE & cz' & HcE & Hcz' & Hproj) & _).
    pose proof Hds as (Hls0 & _ & _ & _ & Hpend & Hdec & _).
    (* the indices decrease from the destination's *)
    assert (Hdesc : ∀ k, k ≤ n → ∀ c, MRes DD Θ M (MkLoc (ls k) (pos_extend ρ0 [κ])) c → cur_idx c ≤ i).
    { induction k as [|k IH]; intros Hk c Hc'.
      - rewrite Hls0, Hρ, cw_loc_eta in Hc'. rewrite (MRes_functional _ _ _ _ (proj2 HM) Hc' Hcl). simpl. lia.
      - destruct (pnc_nur _ (Hpend k ltac:(lia))) as (ck & Hck & _).
        pose proof (IH ltac:(lia) ck Hck). pose proof (Hdec k ltac:(lia) ck c Hck Hc'). lia. }
    pose proof (Hdesc n ltac:(lia) cz' Hcz') as Hzi.
    assert (HrE : root_at cE [κ] = Some (cur_idx cz')) by (unfold root_at; by rewrite Hproj).
    (* B. the occurrence is read at [π_a.κ]; its parent use [N₀] stands at [ρ₀] *)
    destruct (pnc_occ_UseAt tu a tN Ho) as (π & HUa).
    pose proof (UseAt_pos St tu a π tN Htu HUa Ho) as Hpos. rewrite Hctu in Hpos.
    change (vi_pos (vt_inst tN) = pos_extend (loc_pos lu) π) in Hpos.
    assert (π = πa ++ [κ]) as ->.
    { apply (pnc_extend_inj (loc_pos lu)). by rewrite <-Hpos, HtNpos, Hπ2. }
    destruct κ as [K' j'].
    assert (Hrd : ReadAt tu (root_cell tN) (πa ++ [MkKey K' j'])) by (exists a, tN; split_and!; done).
    destruct (lem_read_address tu (root_cell tN) πa K' j' [] Hrd)
      as (aN & tN0 & HUN & HoN & _ & _ & _ & _ & HtR & _).
    pose proof (UseAt_pos St tu aN πa tN0 Htu HUN HoN) as HposN. rewrite Hctu in HposN.
    change (vi_pos (vt_inst tN0) = pos_extend (loc_pos lu) πa) in HposN. rewrite <-Hρ0 in HposN.
    (* C. the two cells' stamps *)
    destruct (pnc_root_stamp St tN0 (occ_valid St tu aN tN0 Htu HoN)) as (ns & Hns).
    destruct (pnc_root_stamp St tN (occ_valid St tu a tN Htu Ho)) as (nt & Hnt).
    rewrite HposN in Hns. rewrite HtNpos in Hnt.
    pose proof (Stamp_written _ _ _ Hns) as Hsw. pose proof (Stamp_written _ _ _ Hnt) as Htw. simpl in Hsw, Htw.
    (* awf:above-mark at [E]: [s] lies below [M(E)(ε)] *)
    destruct (proj2 pnc_awf _ _ _ HE) as (cE2 & τE & HcE2 & _ & _ & Habove).
    pose proof (Habove HEN) as Hmark. unfold EntryPending in Hmark.
    rewrite (MRes_functional _ _ _ _ (proj2 HM) HcE2 HcE) in Hmark.
    assert (Heta : MkPos (pos_region ρ0) (pos_path ρ0) = ρ0) by (by destruct ρ0).
    rewrite Heta in Hmark. pose proof (max_idx_upper _ _ _ Hsw) as Hsle.
    (* [E] stands at [ρ₀]; the type there, and [(K',j')] a path of it *)
    assert (HEpos : loc_pos E = ρ0).
    { destruct HE as (τR & _ & _ & [(_ & [=])|(f & L' & _ & _ & [= ->])]). exact Heta. }
    destruct pnc_ty as (τR & HΘR & HtyR). rewrite <-Hρ in HΘR, HtyR. unfold pos_extend in HΘR, HtyR. simpl in HΘR, HtyR.
    destruct (TypeAt_app_inv _ _ _ _ HtyR) as (τ0 & Ht0 & Hκ).
    assert (HTE : TyAt DD Θ ρ0 τ0) by (exists τR; split; [exact HΘR|exact Ht0]).
    (* swf:cursor-cut at [E], [π₁' = ε], [π₂' = (K',j')] *)
    assert (Hcut : ∃ n1 n2, Stamp St (MkAddr ρ0 (vi_i (vt_inst tN0))) n1 ∧ Stamp St (MkAddr ρ (vi_i (vt_inst tN))) n2 ∧
      n1 < n2).
    { pose proof (pnc_cut E cE τ0 [] [MkKey K' j'] (cur_idx cE) (cur_idx cz') (vi_i (vt_inst tN0)) (vi_i (vt_inst tN)))
        as H.
      unfold Below in H. rewrite HEpos, pos_extend_nil, app_nil_l, Hρ in H.
      apply H; [by apply elem_of_union_l|by left|exact HTE|apply PathOf_nil|exact (TypeAt_PathOf _ _ _ Hκ)|done
        |exact HrE|exact Hsw|lia|exact Htw|lia]. }
    destruct Hcut as (n1 & n2 & H1 & H2 & H12).
    (* swf:node-order at [N₀]: the reverse *)
    assert (Hne' : root_cell tN ≠ MkAddr (vi_pos (vt_inst tN0)) (vi_i (vt_inst tN0))).
    { unfold root_cell. intros [= Hp _]. rewrite HtNpos, HposN in Hp.
      apply (pnc_extend_ne ρ0 (MkKey K' j')). by rewrite Hρ. }
    destruct (pnc_order lu cu τu eu tu tN0 HU Hcu Hτu Htu Hctu (occ_subtrees _ _ _ HoN) (root_cell tN) HtR Hne')
      as (n0 & n' & Hn0 & Hn' & Hlt).
    rewrite HposN in Hn0. unfold root_cell in Hn'. rewrite HtNpos in Hn'.
    rewrite (Stamp_unique _ _ _ _ Hwo H1 Hn0), (Stamp_unique _ _ _ _ Hwo H2 Hn') in H12. lia.
  Qed.

  (** ** lem:parent-node-clear, with its witnesses *)

  (** The destination's resolution and [L_u]'s claims-walk traversal over
      the original store are exhibited; the bound holds at every resolution
      of the destination, every traversal tree from [M(L_u)] at its
      position's type, and every node occurrence of it whose own root cell
      stands at [R.π]. *)
  Theorem lem_parent_node_clear lu π2 :
    lu ∈ ac_U Ω → pos_extend (loc_pos lu) π2 = ρ → π2 ≠ [] →
    (∃ i CF, MRes DD Θ M l (CMk i CF)) ∧
    (∃ cu τu tu eu, MRes DD Θ M lu cu ∧ TyAt DD Θ (loc_pos lu) τu ∧ Valid DD St tu ∧
       vconcl tu = VJ (loc_pos lu) cu τu eu) ∧
    ∀ i CF cu τu tu eu a tN, MRes DD Θ M l (CMk i CF) → MRes DD Θ M lu cu → TyAt DD Θ (loc_pos lu) τu →
      Valid DD St tu → vconcl tu = VJ (loc_pos lu) cu τu eu → occ tu a = Some tN → vi_pos (vt_inst tN) = ρ →
      vi_i (vt_inst tN) ≤ i.
  Proof.
    intros HU Hπ2 Hne. split_and!.
    - destruct (chain_walk_dest t Θ Ω Hv St M HM pnc_nur pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ HNJ)
        as (i & CF & Hcl & _). by exists i, CF.
    - destruct (pnc_walk _ HU) as (cu & Hcu & _ & τu & eu & Hτu & Hvwf).
      destruct (tree_of_VWF _ _ _ _ _ Hvwf) as (tu & Htu & Hctu). by exists cu, τu, tu, eu.
    - intros i CF cu τu tu eu a tN. exact (pnc_bound lu π2 i CF cu τu tu eu a tN HU Hπ2 Hne).
  Qed.
End pnc.
