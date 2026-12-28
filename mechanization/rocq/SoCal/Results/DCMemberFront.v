(** * lem:preservation-dc: swf:member-front at the constructor post-state

    The -dc proof's paragraph "Clause swf:member-front", the Rocq
    counterpart of Lean's [dc_mfront_back], [dc_entry_front],
    [front_le_extend] and [dc_memberFront] ([Results/DCMemberFront.lean]).
    The clause is the production universal one ([MemberFront]): existence
    of a boundary and a frontier, and the bound at every boundary witness,
    every frontier witness and every path.

    Rocq's frontier is a relation ([Front]): the traversal's end where
    the entry is not pending and a traversal exists; [M(E)] where it is
    pending, or (write-once) where no traversal exists. No comparison here
    decides whether a traversal exists: each is by inversion of the given
    witnesses, and existence is built from a disjunction the hypotheses
    supply (post-state allocation well-formedness, [dc_allocwf_core],
    through [front_at_entry]).

    - Boundary transport: [dcm_boundary_back] (a post-state boundary of a
      member other than the destination is an input boundary, the same
      cursor: [N_o ⊆ N], [U_o ∖ {l} ⊆ U], [EndOf] over [S⁺] equal to
      [EndOf] over [S], [cov_member_extend]); [dcm_boundary_dest] (the
      destination's only boundary is its constructor traversal's end [f]);
      [dcm_boundary_exists].
    - Frontier comparison: [front_le_extend] — at an entry whose pending
      membership is unchanged, resolved, over a write-once extension: a
      carried traversal has the same end; [M(E)] stays where it was
      pending or traversal-less, or is bounded by a new end
      (lem:vwf-forward). [dcm_front_dest]: the destination's frontier over
      [S⁺] is [f]. [DCEntryFront] and [dc_entry_front]: every input
      frontier witness of the input entry at [ρ] is at most [f] at every
      path ([entry_front_cases]: at [p = 0] it is [M(E) = d_m] and
      [f = tagNext(d_m)]; at [p > 0] it is [f]).
    - [dc_memberfront_core]: from the rule, input claims-walk and
      member-front, post allocation well-formedness, (R1) [DCRestores] at
      the outputs, (R2) [DCPostBound] and [DCEntryFront]. At [ρ]: the
      destination (boundary [f], frontier [f]) and retained members (input
      clause at the input entry, then [DCEntryFront]); at a strict
      descendant [ρ.π'']: no pending member (item 3), a consumable member
      retained with boundary (R1) item 4's [eu], and any frontier witness
      — a traversal end ([FPlus]) or [M(E)] itself — bounded by item 4;
      outside the family: [SoCal.Results.DCWhere]'s observation and
      membership agreement, boundary transport, the input clause at an
      input frontier witness, and [front_le_extend]. Unwrittenness, absence
      from [N_o] and absence of a traversal are separate hypotheses
      throughout. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Store Results.Store Syntax Envs Results.Envs Resolve
  Results.Resolve Traversal Results.Traversal Results.VWFMeta Decide Deriv Typing Alloc Results.Alloc StoreWF
  Results.StoreWF Results.StoreTags Results.ChainWalk Results.DCStep Results.CoverDatacon Results.CtorOutEntry
  Results.DCRoot Results.DCWhere Results.DCAlloc.

(** ** Frontiers over an extension *)

Section front_cmp.
  Context {DD : Decls} {Θ : Theta}.

  (** An entry's frontier does not fall under a write-once extension that
      keeps its pending membership: by inversion of both witnesses. *)
  Lemma front_le_extend St St' M N N' E cf cf' τ π k :
    WfDecl DD → MAtomsUnique M → Extends St St' → WriteOnce St' → (E ∈ N ↔ E ∈ N') →
    Front DD Θ St M N E cf → Front DD Θ St' M N' E cf' → TyAt DD Θ (loc_pos E) τ → PathOf DD τ π →
    root_at cf π = Some k → ∃ k', root_at cf' π = Some k' ∧ k ≤ k'.
  Proof.
    intros Hwf Hu Hext Hwo HNN (c0 & Hc0 & Hcf) (c1 & Hc1 & Hcf') HT Hp Hk.
    rewrite (MRes_functional _ _ _ _ Hu Hc1 Hc0) in Hcf'.
    destruct Hcf as [(HEN & τ0 & HT0 & Hv)|([HEN|(HWO & Hno)] & ->)].
    - (* a traversal over [S], carried *)
      assert (Hv' : VWF DD St' (loc_pos E) c0 τ0 cf) by (by eapply cov_VWF_extend).
      destruct Hcf' as [(HEN' & τ1 & HT1 & Hv1)|([HEN'|(_ & Hno')] & ->)].
      + rewrite (TyAt_functional _ _ _ HT1 HT0) in Hv1.
        rewrite (lem_vwf_fun_functional_VWF St' _ _ _ _ _ Hwf Hwo Hv1 Hv'). by exists k.
      + exfalso. by apply HEN, HNN.
      + exfalso. apply Hno'. by exists τ0, cf.
    - (* pending at both *)
      destruct Hcf' as [(HEN' & _)|(_ & ->)]; [exfalso; by apply HEN', HNN|by exists k].
    - (* no traversal over [S]: [M(E)], against a new end or itself *)
      destruct Hcf' as [(HEN' & τ1 & HT1 & Hv1)|(_ & ->)]; [|by exists k].
      rewrite (TyAt_functional _ _ _ HT1 HT) in Hv1.
      destruct (lem_vwf_forward St' _ _ _ _ Hwo Hv1) as [Hall _].
      destruct (Hall π Hp) as (k0 & k1 & H0 & H1 & Hle). rewrite Hk in H0. injection H0 as <-. by exists k1.
  Qed.
End front_cmp.

(** The input entry's frontier at the destination's position, bounded by
    the constructor's end [f] at every path. *)
Definition DCEntryFront (DD : Decls) (Θ : Theta) (St : Store) (M : MEnv) (A : AEnv) (N : LocSet) (l : Loc) (τ : Ty)
    (f : cursor) : Prop :=
  ∀ Ein cf, ObsAt DD Θ A (loc_pos l) (OLoc Ein) → Front DD Θ St M N Ein cf →
    ∀ π k, PathOf DD τ π → root_at cf π = Some k → ∃ k', root_at f π = Some k' ∧ k ≤ k'.

(** ** At the rule *)

Section dcm.
  Context {DD : Decls}.
  Context {τs : list Ty} {Ls Ls' : list Atom} {Θ : Theta} {Γ : TEnv} {Σ : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} {K : Con} {l : Loc} {vs : list Val} {t : LTy} {A' : AEnv} {N' U' : LocSet}.
  Context (Hr : Rule_Data DD τs Ls Ls'
    (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K l vs) t (MkAlCtx A' N' U'))).
  Context (St : Store) (M : MEnv) (i : nat) (CF : gmap Key cursor) (f : cursor).
  Context (Hwf : WfDecl DD) (HM : MWF DD Θ M).
  Context (Hext : Extends St (snoc St (MkAddr (loc_pos l) i) K)) (Hwo : WriteOnce (snoc St (MkAddr (loc_pos l) i) K)).
  Context (Hw : ClaimsWalk DD Θ St M U) (Hc : MRes DD Θ M l (CMk i CF)).
  Context (Hf : VWF DD (snoc St (MkAddr (loc_pos l) i) K) (loc_pos l) (CMk i CF) (lty_ty t) f).

  Local Notation ρ := (loc_pos l).
  Local Notation L := (loc_atom l).
  Local Notation τ := (lty_ty t).
  Local Notation Sp := (snoc St (MkAddr (loc_pos l) i) K).

  Lemma dcm_dest_endof : EndOf DD Θ Sp M l f.
  Proof. exists (CMk i CF), τ. split_and!; [done|exact (dcw_tyat Hr)|done]. Qed.

  (** A post-state boundary of a member other than the destination is an
      input boundary, the same cursor. *)
  Lemma dcm_boundary_back lx c :
    lx ≠ l → MemBoundary DD Θ Sp M N' U' lx c → MemBoundary DD Θ St M N U lx c.
  Proof.
    intros Hne [(Hx & Hres)|(Hx & He)].
    - left. split; [by apply (dcw_N_sub Hr)|done].
    - right. destruct (dcw_U_cases Hr lx Hx) as [->|HxU]; [done|]. split; [done|].
      destruct (cov_member_extend St Sp M U lx Hwf (proj2 HM) Hext Hwo Hw HxU)
        as (c0 & τ0 & c0' & tr & _ & _ & _ & _ & _ & HE & HE' & _).
      apply HE. by apply HE' in He.
  Qed.

  Lemma dcm_member_back lx : lx ≠ l → lx ∈ N' ∪ U' → lx ∈ N ∪ U.
  Proof.
    intros Hne [Hx|Hx]%elem_of_union; apply elem_of_union; [left; by apply (dcw_N_sub Hr)|right].
    by destruct (dcw_U_cases Hr lx Hx) as [->|?].
  Qed.

  (** The destination's only boundary is [f]. *)
  Lemma dcm_boundary_dest c : MemBoundary DD Θ Sp M N' U' l c → c = f.
  Proof.
    intros [(Hx & _)|(_ & He)]; [by destruct (dc_dest_not_N' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr)|].
    eapply EndOf_functional; [exact Hwf|exact (proj2 HM)|exact He|exact dcm_dest_endof].
  Qed.

  (** Its only frontier over [S⁺] is [f]. *)
  Lemma dcm_front_dest cf : Front DD Θ Sp M N' l cf → cf = f.
  Proof.
    intros (c0 & Hc0 & Hcf). rewrite (MRes_functional _ _ _ _ (proj2 HM) Hc0 Hc) in Hcf.
    destruct Hcf as [(_ & τ0 & HT0 & Hv)|([Hx|(_ & Hno)] & ->)].
    - rewrite (TyAt_functional _ _ _ HT0 (dcw_tyat Hr)) in Hv. exact (lem_vwf_fun_functional_VWF Sp _ _ _ _ _ Hwf Hwo Hv Hf).
    - by destruct (dc_dest_not_N' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr).
    - exfalso. apply Hno. exists τ, f. split; [exact (dcw_tyat Hr)|done].
  Qed.

  Lemma dcm_front_dest_exists : Front DD Θ Sp M N' l f.
  Proof.
    exists (CMk i CF). split; [done|]. left. split; [exact (dc_dest_not_N' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr)|].
    exists τ. split; [exact (dcw_tyat Hr)|done].
  Qed.

  (** A boundary exists at every resolved member of [N_o ∪ U_o]. *)
  Lemma dcm_boundary_exists lx : lx ∈ N' ∪ U' → MDef DD Θ M lx → ∃ cb, MemBoundary DD Θ Sp M N' U' lx cb.
  Proof.
    intros [Hx|Hx]%elem_of_union [c Hres]; [exists c; left; by split|].
    destruct (dcw_U_cases Hr lx Hx) as [->|HxU]; [exists f; right; split; [done|exact dcm_dest_endof]|].
    destruct (cov_member_extend St Sp M U lx Hwf (proj2 HM) Hext Hwo Hw HxU)
      as (c0 & τ0 & c0' & tr & _ & _ & _ & _ & _ & _ & HE' & _).
    exists c0'. right. split; [done|]. by apply HE'.
  Qed.

  (** The input entry at [ρ], which the rule's [A] premise names. *)
  Lemma dcm_input_entry : ∃ Ein, ObsAt DD Θ A ρ (OLoc Ein).
  Proof.
    destruct (dc_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr) as [Hp Hp0].
    destruct (decide (length τs - num_factored τs τ = 0)) as [H0|H0].
    - destruct (Hp0 H0) as (a & _ & Ho & _). by exists (MkLoc a ρ).
    - destruct (Hp ltac:(lia)) as (a & _ & Ho). by exists (MkLoc a ρ).
  Qed.

  (** ** swf:member-front at the post-state *)

  Theorem dc_memberfront_core :
    MemberFront DD Θ St A M N U → AllocWF DD Θ Sp M A' N' →
    DCRestores DD Θ St M l K τ i CF f A' N' U' → DCPostBound DD St l K τ i f →
    DCEntryFront DD Θ St M A N l τ f →
    MemberFront DD Θ Sp A' M N' U'.
  Proof.
    intros Hmf Halloc' HR1 HR2 Hef R π E lx Ho Hlx Hpos Hdef.
    pose proof (DCRestores_famfacts _ _ _ _ _ _ _ _ _ _ _ _ _ HR1) as HF.
    destruct (front_at_entry Sp M A' N' R π E Hwo Halloc' Ho) as [cf0' Hcf0'].
    destruct (dcm_boundary_exists lx Hlx Hdef) as [cb0' Hcb0'].
    split; [by exists cb0', cf0'|].
    intros cb cf τq π' Hcb Hcf HTq Hπ'.
    destruct (decide (DCFam ρ (MkPos R π))) as [Hin|Hout].
    - destruct (dca_entry Hr Sp M R π E HF Hin Ho)
        as (π'' & iπ & τ' & Heq & Hp'' & Hta & Hty & Hall & HE & HEN & Hres & _ & H3).
      destruct (decide (π'' = [])) as [->|Hne].
      + (* at the destination's own position *)
        rewrite pos_extend_nil in Heq. rewrite Heq, cw_loc_eta in HE. subst E.
        rewrite (dcm_front_dest cf Hcf).
        rewrite Heq in HTq. rewrite (TyAt_functional _ _ _ HTq (dcw_tyat Hr)) in Hπ'.
        destruct (decide (lx = l)) as [->|Hlxl].
        * (* the destination: boundary [f] *)
          rewrite (dcm_boundary_dest cb Hcb).
          destruct (proj2 HR2 π' Hπ') as (k & Hk & _). by exists k, k.
        * (* a retained member: the input clause at the input entry, then [DCEntryFront] *)
          pose proof (dcm_boundary_back lx cb Hlxl Hcb) as Hcb'.
          destruct dcm_input_entry as [Ein HEin].
          assert (HEinR : Observe DD Θ A R π (OLoc Ein)) by (unfold ObsAt in HEin; by rewrite <-Heq in HEin).
          destruct (Hmf R π Ein lx HEinR (dcm_member_back lx Hlxl Hlx) Hpos Hdef) as [(_ & cf0 & _ & Hcf0) Hb].
          assert (HTρ : TyAt DD Θ (MkPos R π) τ) by (rewrite Heq; exact (dcw_tyat Hr)).
          destruct (Hb cb cf0 τ π' Hcb' Hcf0 HTρ Hπ') as (kb & kf0 & Hkb & Hkf0 & Hle).
          destruct (Hef Ein cf0 HEin Hcf0 π' kf0 Hπ' Hkf0) as (kf & Hkf & Hle').
          exists kb, kf. split_and!; [done|done|lia].
      + (* a strict descendant: no pending member; a retained consumable, bounded by (R1) item 4 *)
        destruct (HR1 π'' Hp'') as (iπ2 & τ2 & _ & Hta2 & _ & _ & _ & Hres2 & _ & _ & _ & _ & H4).
        rewrite <-Heq in Hres2. rewrite HE in Hres. rewrite (MRes_functional _ _ _ _ (proj2 HM) Hres2 Hres) in H4.
        rewrite (TypeAt_functional _ _ _ _ Hta2 Hta) in H4.
        rewrite (TyAt_functional _ _ _ HTq Hty) in Hπ'.
        apply elem_of_union in Hlx as [HxN|HxU]; [exfalso; by apply (H3 Hne lx HxN)|].
        destruct lx as [Lx q]. simpl in Hpos. subst q.
        rewrite <-Heq in H4. destruct (H4 Hne Lx HxU) as (cu & eu & Hcu & Hvu & _ & _ & Hb).
        assert (Hcbe : cb = eu).
        { destruct Hcb as [(HxN & _)|(_ & He)]; [exfalso; by apply (H3 Hne _ HxN)|].
          eapply EndOf_functional; [exact Hwf|exact (proj2 HM)|exact He|].
          exists cu, τ'. split_and!; [done|exact Hty|done]. }
        subst cb. destruct (Hb π' Hπ') as (ka & kbi & Hka & Hkbi & Hab & HFP).
        destruct Hcf as (c0 & Hc0 & Hcf). rewrite HE in Hc0. rewrite (MRes_functional _ _ _ _ (proj2 HM) Hc0 Hres) in Hcf.
        destruct Hcf as [(_ & τ1 & HT1 & Hv1)|([HxN|(_ & _)] & ->)].
        * rewrite HE in HT1. rewrite (TyAt_functional _ _ _ HT1 Hty) in Hv1.
          assert (Hv1' : VWF DD Sp (MkPos R π) iπ τ' cf) by (rewrite HE in Hv1; exact Hv1).
          destruct (HFP cf (or_introl Hv1')) as (kc & Hkc & Hle). by exists ka, kc.
        * exfalso. by apply HEN.
        * by exists ka, kbi.
    - (* outside the family: the input clause and the frontier comparison *)
      apply (dcw_obs_out Hr) in Ho as HoA; [|done].
      assert (HEpos : loc_pos E = MkPos R π).
      { apply Observe_loc_iff in HoA as (? & ? & ? & _ & _ & _ & _ & ->). done. }
      assert (HEN : E ∈ N ↔ E ∈ N') by (symmetry; apply (dcw_N_out Hr); by rewrite HEpos).
      assert (Hlxl : lx ≠ l) by (intros ->; apply Hout; rewrite <-Hpos; apply DCFam_self).
      pose proof (dcm_boundary_back lx cb Hlxl Hcb) as Hcb'.
      destruct (Hmf R π E lx HoA (dcm_member_back lx Hlxl Hlx) Hpos Hdef) as [(_ & cf0 & _ & Hcf0) Hb].
      destruct (Hb cb cf0 τq π' Hcb' Hcf0 HTq Hπ') as (kb & kf0 & Hkb & Hkf0 & Hle).
      destruct (front_le_extend St Sp M N N' E cf0 cf τq π' kf0 Hwf (proj2 HM) Hext Hwo HEN Hcf0 Hcf
        ltac:(by rewrite HEpos) Hπ' Hkf0) as (kf & Hkf & Hle').
      exists kb, kf. split_and!; [done|done|lia].
  Qed.
End dcm.

(** ** The input entry's frontier at [ρ], at the constructor instance *)

Section dcm_tree.
  Context {DD : Decls} {FD : list FunDecl}.
  Context (τs : list Ty) (Ls Ls' : list Atom) (Θ : Theta) (Γ : TEnv) (Σ : LocSet) (C : CEnv) (A : AEnv)
    (N U : LocSet) (K : Con) (l : Loc) (vs : list Val) (t : LTy) (A' : AEnv) (N' U' : LocSet)
    (ks : list (rtree TLabel)).
  Context (HvD : TValid DD FD (RNode (MkTLabel (RData τs Ls Ls')
    (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K l vs) t (MkAlCtx A' N' U')))) ks)).
  Context (St : Store) (M : MEnv) (HM : MWF DD Θ M) (Hwf : WfDecl DD) (Hwl : WLog (AllocPos DD Θ M) St)
    (Hcr : CReal DD Θ St C M) (Hnur : Nursery DD Θ St M N) (Hwalk : ClaimsWalk DD Θ St M U).
  Context (i : nat) (CF : gmap Key cursor) (Hc : MRes DD Θ M l (CMk i CF)).

  Theorem dc_entry_front f :
    VWF DD (snoc St (MkAddr (loc_pos l) i) K) (loc_pos l) (CMk i CF) (lty_ty t) f →
    DCEntryFront DD Θ St M A N l (lty_ty t) f.
  Proof.
    intros Hf Ein cf HE Hcf π k Hp Hk.
    destruct (entry_front_cases _ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K l vs) t (MkAlCtx A' N' U') HvD eq_refl
      St M HM Hcr Hnur Hwalk [] τs Ls Ls' Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) K l vs t (MkAlCtx A' N' U')
      eq_refl eq_refl (AEnvEq_of_eq A A eq_refl) eq_refl eq_refl i CF Ein Hwf Hwl Hc HE)
      as (fc0 & _ & Huniq & _ & Hp0 & Hpp).
    rewrite <-(Huniq f Hf) in Hp0, Hpp.
    destruct (decide (length τs - num_factored τs (lty_ty t) = 0)) as [H0|H0].
    - destruct (Hp0 H0) as (dm & _ & _ & -> & Hfr). rewrite (Hfr cf Hcf) in Hk.
      exact (root_at_tag_next_le dm π k Hk).
    - destruct (Hpp ltac:(lia)) as [_ Hfr]. rewrite (Hfr cf Hcf) in Hk. by exists k.
  Qed.
End dcm_tree.
