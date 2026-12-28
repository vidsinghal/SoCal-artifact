(** * lem:constructor-claim-below: bounds on consumable values below a constructor

    The Rocq counterpart of Lean's [lem_constructor_claim_below]
    ([Results/ConstructorClaimBelow.lean]).

    The setting is lem:claim-descends's, read at the root input only: ⊢data,
    a write log at the allocated positions, a valid clause-complete
    derivation [t] of the expression judgment at [Θ], its input [A] and [M]
    of their sorts, store well-formedness of the root input components with
    [M] and [S], global binder uniqueness and scope discipline
    ([SinglyBoundAgainst]), the output's [U] at [ε], and [A] observing a
    location at [R.ε]. [J] is a T-DataConstructor node of [t] at [pJ] whose
    [C], [A] (pointwise), [N] and [U] are the root's, at destination
    [L^{R.π}], with [M(L^{R.π}) = ⟨i⟩CF]. Its result cursor is an end of
    the traversal over the appended store [S'' = S · (R.π[i], K)]
    (lem:chain-walk). Every node is read at its own [Θ], which agrees with
    the root's at [R] ([theta_grows] and the root's observation at [R.ε]).

    - [ccb_prelim] (the Preliminary): on a branch through [In(J)], a
      T-DataConstructor at [J]'s destination is [J]: the earlier of two
      removes the destination, whose atom is free (lem:root-atom-unbound),
      and a free atom does not re-enter.
    - [ccb_partA], [ccb_down] (Part A): a pending destination strictly below
      [R.π] of a constructor on the branch is refuted, descending by
      lem:claim-descends to [R.π], where the chain root of [A(R.π)] is read
      at [J]'s own chain.
    - The links (B1, B3b; inside [lem_constructor_claim_below]): the
      consumer [K] lem:claim-ascent returns has
      its field links [1 … j] among the root [C]'s entries and pending at
      the root input. At [K = J] they are [J]'s own; otherwise by induction,
      a link recorded only by an enclosing T-LetLoc-Advance-Field being
      refuted through lem:entry-follows.
    - [lem_constructor_claim_below]: the three conclusions, first with every
      resolution, traversal end and projection exhibited, then at every
      witness. The bound at the field's paths is swf:member-front at the
      [j]-th link, with the frontier of [A(R.π)] read as [J]'s result by
      lem:entry-front-identity (B3a, applied in B1 as well).

    Not assumed: constraint acyclicity, invariants at interior judgments,
    lem:advance-claim-below, lem:family-frontier, preservation. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Names Results.Names Rename Envs Results.Envs Resolve Results.Resolve Traversal Results.Traversal Results.VWFMeta
  Deriv Results.Deriv Chains Results.Chains Typing Results.Typing Coherent Results.Coherent Prepare Admission
  Results.Admission Alloc Results.Alloc StoreWF Results.AllocDomain Results.OutputAtoms Flow Results.Flow
  Results.Weaken Results.CEnv Results.Nursery Results.ClaimFlow Results.CallDisjoint Results.BinderScope
  Results.RootAtom Results.ChainDense Results.ClaimDescends Results.ClaimAscent Results.EntryFollows
  Results.ChainForward Results.LivePrefix Results.ClaimDescendsFull Results.ClaimBelow Results.ChainWalk.

(** ** T-DataConstructor's conditions not read by [rule_data_inv] *)

Lemma rule_data_more {DD} Θ G Ω K l args t Ω' τs Ls Ls' :
  Rule_Data DD τs Ls Ls' (MkEJ Θ G Ω (EData K l args) t Ω') →
  ¬ InFieldLinks (tc_C G) l ∧
  (∀ jj, 1 ≤ jj → jj ≤ num_factored τs (lty_ty t) → MkLoc (loc_atom l) (pos_extend (loc_pos l) [MkKey K jj]) ∈ ac_U Ω) ∧
  (∀ x, x ∈ ac_N Ω' → x ≠ l).
Proof.
  destruct G as [Γ Σ C], Ω as [A N U], Ω' as [A' N' U']. simpl.
  intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hnl & _ & _ & _ & _ & HUf & _ & _ & HN' & _).
  split_and!; [done|done|]. intros x Hx. apply HN' in Hx as (_ & ? & _). done.
Qed.

Lemma BN_data_in t c lab j : label_at t c = Some lab → lconcl lab = JExp j → BN t (MkBnd c SIn) = ac_N (ej_in j).
Proof. intros Hl Hj. unfold BN. simpl. by rewrite (nodeJ_label t c _ _ Hl Hj). Qed.

Lemma BN_data_out t c lab j : label_at t c = Some lab → lconcl lab = JExp j → BN t (MkBnd c SOut) = ac_N (ej_out j).
Proof. intros Hl Hj. unfold BN. simpl. by rewrite (nodeJ_label t c _ _ Hl Hj). Qed.

Lemma BU_data_in t c lab j : label_at t c = Some lab → lconcl lab = JExp j → BU t (MkBnd c SIn) = ac_U (ej_in j).
Proof. intros Hl Hj. unfold BU. simpl. by rewrite (nodeJ_label t c _ _ Hl Hj). Qed.

(** A T-DataConstructor's input boundary is followed by its output: a
    later boundary on a flow is reached through [Out(c)]. *)
Lemma flow_after_data t c b :
  rname_at t c = Some NDataR → Flow t (MkBnd c SIn) b → b ≠ MkBnd c SIn → Flow t (MkBnd c SOut) b.
Proof.
  intros Hrn (H1 & H2 & Hr) Hne. apply rtc_inv in Hr as [Heq|(y & Hg & Hry)]; [by subst|].
  pose proof (Gen_from_in_data t c y Hg Hrn) as ->. split_and!; [exact (proj2 (Gen_BndIn _ _ _ Hg))|done|done].
Qed.

Lemma JC_exp Θ G Ω e t Ω' : JC (JExp (MkEJ Θ G Ω e t Ω')) = Some (tc_C G).
Proof. by destruct G. Qed.

Lemma FieldConsumes_DestAt {DD} t c x d κ : FieldConsumes DD t c x d κ → DestAt (DD := DD) t c d.
Proof. intros (τs & Ls & Ls' & Θc & Γc & Σc & Cc & Ac & Nc & Uc & K & args & tc & Ac' & Nc' & Uc' & jj & HD & _). by do 16 eexists. Qed.

(** ** The setting *)

Section ccb.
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
  Local Notation m := (num_factored τs (lty_ty tJ)).
  Local Notation p := (length τs - num_factored τs (lty_ty tJ)).
  Local Notation C0 := (tc_C G).

  Lemma ccb_cr : CReal DD Θ St C0 M. Proof. apply Hswf. Qed.
  Lemma ccb_nur : Nursery DD Θ St M (ac_N Ω). Proof. apply Hswf. Qed.
  Lemma ccb_walk : ClaimsWalk DD Θ St M (ac_U Ω). Proof. apply Hswf. Qed.
  Lemma ccb_mf : MemberFront DD Θ St (ac_A Ω) M (ac_N Ω) (ac_U Ω). Proof. apply Hswf. Qed.
  Lemma ccb_uses : ChainsUses C0 (ac_N Ω). Proof. apply Hswf. Qed.
  Lemma ccb_sc : ScopeDisc e. Proof. exact (SinglyBound_ScopeDisc_main _ _ _ _ Hsb). Qed.
  Lemma ccb_wo : WriteOnce St. Proof. apply Hwl. Qed.
  Lemma ccb_E : ExpClause (tconcl t). Proof. by rewrite Hc. Qed.
  Lemma ccb_EP : IsExpOrPat (tconcl t). Proof. by rewrite Hc. Qed.

  (** Pending and consumable members are apart. *)
  Lemma ccb_disj x : x ∈ ac_U Ω → x ∈ ac_N Ω → False.
  Proof. intros HU HN. exact (Nursery_ClaimsWalk_disjoint _ _ _ _ _ (proj2 HM) ccb_nur ccb_walk HN HU). Qed.

  Definition ccb_facts := cw_facts t Θ G Ω e τ̂ Ω' Hv Hc St M ccb_nur pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ HCJ HAJ HNJ HUJ.

  Lemma ccb_rule : Rule_Data DD τs Ls Ls' (MkEJ ΘJ GJ ΩJ (EData K l args) tJ ΩJ').
  Proof. exact (cw_rule t Hv pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ). Qed.

  (** A node's [Θ] agrees with the root's at [R]. *)
  Lemma ccb_theta c lab : label_at t c = Some lab → judg_theta (lconcl lab) !! pos_region ρ = Θ !! pos_region ρ.
  Proof.
    intros Hl. pose proof (theta_grows (DD := DD) (FD := FD) t c lab Hv ccb_EP Hl) as Hsub. rewrite Hc in Hsub.
    exact (Observe_theta_sub DD _ _ _ _ _ _ Hsub HE0).
  Qed.

  (** [J]'s own chain: the chain root of its [L_m^ρ] is its destination. *)
  Lemma ccb_jroot : ∀ k a, k ≤ m → (L :: Ls) !! k = Some a → ChainRoot C0 (MkLoc a ρ) l.
  Proof.
    destruct ccb_facts as (_ & _ & HLs & _ & Hfac & _).
    pose proof (proj1 (rule_data_more _ _ _ _ _ _ _ _ _ _ _ ccb_rule)) as Hnl. rewrite HCJ in Hnl.
    induction k as [|k IH]; intros a Hk Ha.
    - simpl in Ha. injection Ha as <-. rewrite cw_loc_eta. by apply CR_base.
    - destruct (Hfac (S k) ltac:(lia) ltac:(lia)) as (aj & aj1 & τj & Haj & Haj1 & _ & HC).
      rewrite Ha in Haj. injection Haj as <-. replace (S k - 1) with k in Haj1 by lia.
      eapply CR_step; [exact HC|done|]. apply (IH aj1); [lia|done].
  Qed.

  (** ** The Preliminary *)

  Lemma ccb_HBJ : HasBnd t pJ.
  Proof. apply (HasBnd_nonval t pJ _ _ Hv HJ eq_refl). by intros v Hv'. Qed.

  Lemma ccb_lN : l ∈ ac_N Ω.
  Proof. destruct ccb_facts as (_ & _ & _ & _ & _ & _ & _ & HlN & _). exact HlN. Qed.

  Lemma ccb_lfree : FreeAtom t L.
  Proof. exact (rootN_free t Θ G Ω e τ̂ Ω' Hv Hcc Hc ccb_sc l ccb_lN). Qed.

  Theorem ccb_prelim Sb c :
    Branch t Sb → MkBnd pJ SIn ∈ Sb → DestAt (DD := DD) t c l → MkBnd c SIn ∈ Sb → c = pJ.
  Proof.
    intros HS HJS (τs2 & Ls2 & Ls2' & Θc & Γc & Σc & Cc & Ac & Nc & Uc & K2 & args2 & tc & Ac' & Nc' & Uc' & HD) HcS.
    destruct (decide (c = pJ)) as [|Hne]; [done|exfalso].
    pose proof HD as [Hlc Hrc].
    destruct (rule_data_more _ _ _ _ _ _ _ _ _ _ _ Hrc) as (_ & _ & HNc'). simpl in HNc'.
    destruct (rule_data_inv _ _ _ _ _ _ _ _ _ _ _ Hrc) as (_ & _ & _ & _ & _ & _ & _ & _ & HlNc & _). simpl in HlNc.
    assert (HJout : ¬ l ∈ ac_N ΩJ').
    { destruct (rule_data_more _ _ _ _ _ _ _ _ _ _ _ ccb_rule) as (_ & _ & H). intros Hx. by apply (H l). }
    destruct (proj2 (proj1 HS) _ _ HcS HJS) as [Hf|Hf].
    - pose proof (flow_after_data t c _ ltac:(unfold rname_at; by rewrite Hlc) Hf ltac:(by intros [= ?])) as Hf'.
      apply (free_not_reenter t Hv l _ _ ccb_lfree Hf').
      + rewrite (BN_data_out t c _ _ Hlc eq_refl). simpl. intros Hx. by apply (HNc' l).
      + rewrite (BN_data_in t pJ _ _ HJ eq_refl). simpl. rewrite HNJ. exact ccb_lN.
    - pose proof (flow_after_data t pJ _ ltac:(unfold rname_at; by rewrite HJ) Hf ltac:(by intros [= ?])) as Hf'.
      apply (free_not_reenter t Hv l _ _ ccb_lfree Hf').
      + rewrite (BN_data_out t pJ _ _ HJ eq_refl). exact HJout.
      + rewrite (BN_data_in t c _ _ Hlc eq_refl). exact HlNc.
  Qed.

  (** ** Part A *)

  (** The closing reading, at [J]'s own chain: a constructor on the branch
      taking the factored field [κ] of a destination [L_z^ρ], with that
      field pending at the root input and [L_z^ρ] the chain root of a
      pending [A(ρ)], cannot exist. *)
  Theorem ccb_partA Sb z κ cz Ee :
    Branch t Sb → MkBnd pJ SIn ∈ Sb →
    FieldConsumes DD t cz (MkLoc z (pos_extend ρ [κ])) (MkLoc z ρ) κ → MkBnd cz SIn ∈ Sb →
    MkLoc z (pos_extend ρ [κ]) ∈ ac_N Ω →
    ObsAt DD Θ (ac_A Ω) ρ (OLoc Ee) → Ee ∈ ac_N Ω → ChainRoot C0 Ee (MkLoc z ρ) → False.
  Proof.
    intros HS HJS Hfc HczS HzN HEe HEeN Hroot.
    destruct ccb_facts as (_ & _ & _ & _ & _ & _ & _ & _ & _ & HAp & HA0 & HLsU).
    destruct (decide (p = 0)) as [Hp0|Hp0].
    - destruct (HA0 Hp0) as (a & Ha & Ho & _).
      assert (Ee = MkLoc a ρ) as -> by (by injection (Observe_functional _ _ _ _ _ HEe Ho)).
      pose proof (ChainRoot_functional _ _ _ _ Hroot (ccb_jroot m a ltac:(lia) Ha)) as Hzl.
      destruct Hfc as (τs2 & Ls2 & Ls2' & Θc & Γc & Σc & Cc & Ac & Nc & Uc & K2 & args2 & tc & Ac' & Nc' & Uc' & jj &
        HD & -> & Hj1 & Hj2 & _).
      rewrite Hzl in HD. assert (Hz : z = L) by (by rewrite <-Hzl). subst z.
      assert (Hcz : cz = pJ) by (apply (ccb_prelim Sb cz HS HJS); [by do 16 eexists|done]). subst cz.
      destruct HD as [Hlc Hrc].
      destruct (rule_data_more _ _ _ _ _ _ _ _ _ _ _ Hrc) as (_ & HUf & _).
      pose proof (HUf jj Hj1 Hj2) as Hx. simpl in Hx.
      assert (HUc : Uc = ac_U Ω).
      { rewrite <-HUJ. pose proof (BU_data_in t pJ _ _ Hlc eq_refl) as H1. pose proof (BU_data_in t pJ _ _ HJ eq_refl) as H2.
        simpl in H1, H2. by rewrite <-H1, H2. }
      rewrite HUc in Hx. exact (ccb_disj _ Hx HzN).
    - destruct (HAp ltac:(lia)) as (a & Ha & Ho).
      assert (Ee = MkLoc a ρ) as -> by (by injection (Observe_functional _ _ _ _ _ HEe Ho)).
      exact (ccb_disj _ (HLsU _ _ Ha) HEeN).
  Qed.

  (** A pending destination strictly below [R.π], of a constructor on the
      branch, is refuted: lem:claim-descends descends to the parent
      position, down to [R.π], where [ccb_partA] applies. *)
  Theorem ccb_down Sb : Branch t Sb → MkBnd pJ SIn ∈ Sb →
    ∀ n π1 c a, length π1 = S n → DestAt (DD := DD) t c (MkLoc a (pos_extend ρ π1)) → MkBnd c SIn ∈ Sb →
      MkLoc a (pos_extend ρ π1) ∈ ac_N Ω → False.
  Proof.
    intros HS HJS n. induction n as [|n IH]; intros π1 c a Hlen Hd HcS HaN;
      (destruct (exists_last (l := π1)) as (π0 & κ & ->); [by intros ->; simpl in Hlen|]);
      rewrite <-pos_extend_app in Hd, HaN;
      (destruct (lem_claim_descends DD FD t Θ G Ω e τ̂ Ω' St M Lb Rb Sb (pos_extend ρ π0) κ E0 a c Hwf Hwl Hv Hcc Hc
        Hsort HM Hswf Hsb Hout HE0 Hd HaN HS HcS) as (n' & ls & ks & cz & Hds & E & HE & HEN & _));
      pose proof Hds as (_ & _ & _ & _ & Hpend & _ & ((_ & HczS & _) & _ & _) & Hfc & HzN & E' & HE' & Hroot).
    - destruct π0; [|rewrite length_app in Hlen; simpl in Hlen; lia].
      rewrite pos_extend_nil in Hfc, HzN, Hpend, Hroot, HE, HE'.
      assert (E' = E) as -> by (by injection (Observe_functional _ _ _ _ _ HE' HE)).
      exact (ccb_partA Sb (ls n') κ cz E HS HJS Hfc HczS (Hpend n' ltac:(lia)) HE HEN Hroot).
    - apply (IH π0 cz (ls n')); [rewrite length_app in Hlen; simpl in Hlen; lia|exact (FieldConsumes_DestAt _ _ _ _ _ Hfc)
        |exact HczS|exact HzN].
  Qed.

  (** The branch through [In(D)] and [In(J)]. *)
  Lemma ccb_branch : ∃ Sb, Branch t Sb ∧ MkBnd [] SIn ∈ Sb ∧ MkBnd pJ SIn ∈ Sb.
  Proof.
    pose proof (proj1 (sandwich t Hv Hcc ccb_E (MkBnd pJ SIn) ccb_HBJ)) as Hfl.
    exact (proj1 (comparable_iff_branch t (MkBnd [] SIn) (MkBnd pJ SIn)) (or_introl Hfl)).
  Qed.

  (** ** B3a: the bound, from the [j]-th link of the consumer's own chain

      Given the consumer's field links [1 … j] among the root [C]'s
      entries, the [j]-th pending at the root input: its realization holds
      the consumable's traversal end at [κ] (swf:constraints, its earlier
      links carrying the projection, swf:claims-walk with lem:vwf-fun (1));
      swf:member-front at the [j]-th link bounds it by the frontier of
      [A(R.π)], which lem:entry-front-identity reads as [J]'s result below
      the root. *)
  Theorem ccb_tail i CF Lu K2 jj (lsK : nat → Atom) τj :
    MRes DD Θ M l (CMk i CF) → 1 ≤ jj → lsK 0 = Lu →
    MkLoc Lu ρ ∈ ac_N Ω → MkLoc Lu (pos_extend ρ [MkKey K2 jj]) ∈ ac_U Ω →
    (∀ k, 1 ≤ k → k ≤ jj → ∃ τk, C0 !! MkLoc (lsK k) ρ =
       Some (LAdvField (MkLoc (lsK (k - 1)) ρ) K2 k (MkLTy τk (MkLoc Lu (pos_extend ρ [MkKey K2 k]))))) →
    C0 !! MkLoc (lsK jj) ρ =
      Some (LAdvField (MkLoc (lsK (jj - 1)) ρ) K2 jj (MkLTy τj (MkLoc Lu (pos_extend ρ [MkKey K2 jj])))) →
    MkLoc (lsK jj) ρ ∈ ac_N Ω → TyAt DD Θ (pos_extend ρ [MkKey K2 jj]) τj →
    ∃ cx ce fc, MRes DD Θ M (MkLoc Lu (pos_extend ρ [MkKey K2 jj])) cx ∧
      VWF DD St (pos_extend ρ [MkKey K2 jj]) cx τj ce ∧
      VWF DD (snoc St (MkAddr ρ i) K) ρ (CMk i CF) τ fc ∧
      TypeAt DD τ [MkKey K2 jj] τj ∧
      ∀ πe, PathOf DD τj πe → ∃ a b, root_at ce πe = Some a ∧ root_at fc (MkKey K2 jj :: πe) = Some b ∧ a ≤ b.
  Proof.
    intros Hcl Hj1 H0 HdN HxU Hlinks HCj HjN HTj.
    set (κ := MkKey K2 jj) in *.
    destruct ccb_facts as (_ & HTr & _).
    (* the type at [κ] below [τ] *)
    assert (Hτκ : TypeAt DD τ [κ] τj).
    { destruct HTr as (τR & HΘR & HtR). destruct HTj as (τR' & HΘR' & HtR'). simpl in HΘR', HtR'.
      rewrite HΘR in HΘR'. injection HΘR' as <-. destruct (TypeAt_app_inv _ _ _ _ HtR') as (τ0 & H0' & H1).
      by rewrite (TypeAt_functional _ _ _ _ H0' HtR) in H1. }
    (* the consumable's traversal (swf:claims-walk) *)
    destruct (ccb_walk _ HxU) as (cx & Hcx & _ & τx & ce & HTx & Hce). simpl in HTx, Hce.
    assert (τx = τj) as -> by (eapply TyAt_functional; eauto).
    (* [M(L_u^ρ)↓κ = M(L_u^{ρ.κ})], carried along the earlier links *)
    destruct (ccb_nur _ HdN) as (c0 & Hc0 & _).
    pose proof (MRes_child M Lu ρ κ c0 cx HM Hc0 Hcx) as Hpx.
    destruct (proj_preserved (DD := DD) (Θ := Θ) St C0 M ρ K2 jj lsK (jj - 1) c0 cx (proj2 HM) ccb_cr
      ltac:(intros k Hk1 Hk2; destruct (Hlinks k Hk1 ltac:(lia)) as (τk & Hk); exists k, (MkLTy τk (MkLoc Lu (pos_extend ρ [MkKey K2 k])));
            split; [lia|exact Hk])
      ltac:(by rewrite H0) Hpx (jj - 1) ltac:(lia)) as (c'' & Hc'' & Hp'').
    (* the [j]-th link's realization *)
    pose proof (ccb_cr _ _ HCj) as Hre. apply Realizes_Field_iff in Hre as (_ & cj & c' & ck & g & Hcj & Hc' & Hpk & HVk & ->).
    rewrite (MRes_functional _ _ _ _ (proj2 HM) Hc' Hc'') in Hpk. rewrite Hp'' in Hpk. injection Hpk as <-.
    simpl in HVk.
    assert (g = ce) as -> by exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ Hwf ccb_wo HVk Hce).
    (* [J]'s result, and the frontier of [A(R.π)] *)
    destruct (lem_chain_walk t Θ G Ω e τ̂ Ω' Hv Hc St M HM ccb_cr ccb_nur ccb_walk pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ'
      HJ HCJ HAJ HNJ HUJ i CF Hwl Hcl) as (_ & _ & _ & _ & _ & _ & fc & tr & Hfc & _).
    destruct (entry_front_entry t Θ G Ω e τ̂ Ω' Hv Hc St M ccb_nur pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ HCJ HAJ HNJ HUJ)
      as (Ee & HEe).
    destruct (lem_entry_front_identity t Θ G Ω e τ̂ Ω' Hv Hc St M HM ccb_cr ccb_nur ccb_walk pJ τs Ls Ls' ΘJ GJ ΩJ K l args
      tJ ΩJ' HJ HCJ HAJ HNJ HUJ i CF Ee Hwf Hwl Hcl HEe) as ((cf & Hcf) & Hid).
    exists cx, ce, fc. split_and!; [done|done|done|done|].
    intros πe Hπe.
    assert (Hπκ : PathOf DD τ (κ :: πe)) by exact (PathOf_app _ [κ] _ πe Hτκ Hπe).
    (* swf:member-front at the [j]-th link *)
    destruct (ccb_mf (pos_region ρ) (pos_path ρ) Ee (MkLoc (lsK jj) ρ) HEe ltac:(by apply elem_of_union_l)
      ltac:(simpl; by rewrite pos_eta) ltac:(by exists (replace c' κ ce))) as [_ Hall].
    destruct (Hall (replace c' κ ce) cf τ (κ :: πe) ltac:(left; split; done) Hcf ltac:(by rewrite pos_eta) Hπκ)
      as (kb & kf & Hkb & Hkf & Hle).
    destruct (Hid fc cf Hfc Hcf (κ :: πe) Hπκ ltac:(done)) as (x & Hx1 & Hx2).
    exists kb, kf. split_and!; [|..|done].
    - rewrite <-Hkb. apply root_at_proj. by rewrite proj_replace_eq.
    - rewrite <-Hkf. apply root_at_proj. by rewrite Hx1, Hx2.
  Qed.

  Local Notation S'' i := (snoc St (MkAddr (loc_pos l) i) K).

  (** ** lem:constructor-claim-below, with its witnesses *)
  Theorem lem_constructor_claim_below i CF π'' Lu :
    MRes DD Θ M l (CMk i CF) → PathOf DD τ π'' → π'' ≠ [] → MkLoc Lu (pos_extend ρ π'') ∈ ac_U Ω →
    (∃ K2 jj τs2, π'' = [MkKey K2 jj] ∧ InCtors DD τ K2 τs2 ∧ 1 ≤ jj ∧ jj ≤ num_factored τs2 τ) ∧
    ∃ τκ cx ce fc, TypeAt DD τ π'' τκ ∧ TyAt DD Θ (pos_extend ρ π'') τκ ∧
      MRes DD Θ M (MkLoc Lu (pos_extend ρ π'')) cx ∧ VWF DD St (pos_extend ρ π'') cx τκ ce ∧
      VWF DD (S'' i) ρ (CMk i CF) τ fc ∧
      (∃ iκ, root_at fc π'' = Some iκ ∧ cur_idx cx < iκ) ∧
      (∀ πe, PathOf DD τκ πe → ∃ a b, root_at ce πe = Some a ∧ root_at fc (π'' ++ πe) = Some b ∧ a ≤ b).
  Proof.
    intros Hcl Hπ Hne HU.
    destruct ccb_branch as (Sb & HS & Hin & HJin).
    destruct (exists_last Hne) as (π0 & κ & ->).
    assert (HU1 : MkLoc Lu (pos_extend (pos_extend ρ π0) [κ]) ∈ ac_U Ω) by (by rewrite pos_extend_app).
    destruct (lem_claim_ascent DD FD t Θ G Ω e τ̂ Ω' St M Lb Rb Sb (pos_extend ρ π0) κ E0 Lu Hwf Hwl Hv Hcc Hc Hsort HM
      Hswf Hsb Hout HE0 HU1 HS Hin) as (c & Hfirst & [(Hfc & HdN & _)|((La & n & ls & ks & cz & _ & _ & Hds & _) & _)]).
    2: { (* the chain-mediated alternative is refuted (Part A at one key, or the descent) *)
      exfalso. pose proof Hds as (_ & _ & _ & _ & Hpend & _ & ((_ & HczS & _) & _ & _) & Hfc & HzN & E' & HE' & Hroot).
      destruct π0 as [|κ0 π0'].
      - rewrite pos_extend_nil in Hfc, HzN, Hpend, Hroot, HE', Hds.
        destruct (descends_closing DD FD t Θ G Ω e τ̂ Ω' St M Sb ρ κ La c n ls ks cz Hv Hcc Hc ccb_wo Hsort HM ccb_cr ccb_nur
          ccb_uses Hds) as (E & HE & HEN & _).
        assert (E' = E) as -> by (by injection (Observe_functional _ _ _ _ _ HE' HE)).
        exact (ccb_partA Sb (ls n) κ cz E HS HJin Hfc HczS (Hpend n ltac:(lia)) HE HEN Hroot).
      - exact (ccb_down Sb HS HJin (length π0') (κ0 :: π0') cz (ls n) eq_refl (FieldConsumes_DestAt _ _ _ _ _ Hfc) HczS HzN). }
    destruct Hfirst as ((_ & HcS & _) & _ & _).
    (* A: the consumable stands one key below [R.π] *)
    destruct π0 as [|κ0 π0'].
    2: { exfalso. exact (ccb_down Sb HS HJin (length π0') (κ0 :: π0') c Lu eq_refl (FieldConsumes_DestAt _ _ _ _ _ Hfc) HcS HdN). }
    simpl. rewrite pos_extend_nil in Hfc, HdN, HU1. simpl in HU.
    destruct Hfc as (τs2 & Ls2 & Ls2' & Θc & Γc & Σc & Cc & Ac & Nc & Uc & K2 & args2 & tc & Ac' & Nc' & Uc' & jj &
      HD & -> & Hj1 & Hj2 & _).
    pose proof HD as [Hlc Hrc].
    pose proof (ccb_theta c _ Hlc) as Hθc. simpl in Hθc.
    destruct (rule_data_inv _ _ _ _ _ _ _ _ _ _ _ Hrc)
      as (HK2 & HT2 & Hlen2 & HLs2 & HLs2' & Hfac2 & _ & _ & HdNc & HLsN2 & _). simpl in HT2, Hfac2, HdNc, HLsN2.
    destruct ccb_facts as (_ & HTr & _).
    assert (Htc : lty_ty tc = τ) by (eapply TyAt_functional; [exact (TyAt_theta_eq Θc Θ ρ _ Hθc HT2)|exact HTr]).
    (* the field's type at [ρ.κ]: [K]'s own value premise, read at the root's [Θ] *)
    destruct (Hfac2 jj Hj1 Hj2) as (ajj & ajj1 & τj & _ & _ & Hτj & _).
    assert (HTj : TyAt DD Θ (pos_extend ρ [MkKey K2 jj]) τj).
    { pose proof Hlc as Hlc'. unfold label_at in Hlc'. destruct (subtree_at t c) as [sc|] eqn:Hsc'; [|done].
      injection Hlc' as Hlc'. pose proof (TValid_subtree _ _ _ Hv Hsc') as Hvc. destruct sc as [labc ksc].
      simpl in Hlc'. subst labc. apply adequacy_Data in Hvc as (_ & Hlenk & Hks).
      destruct (lookup_lt_is_Some_2 args2 (jj - 1)) as [v Hvj]; [apply lookup_lt_Some in Hτj; lia|].
      destruct (lookup_lt_is_Some_2 ksc (jj - 1)) as [kc Hkc]; [apply lookup_lt_Some in Hvj; lia|].
      destruct (Hks (jj - 1) v kc Hvj Hkc) as (Hvk & H1 & _).
      destruct (H1 ltac:(lia)) as (τj' & Hτj' & Hp). rewrite Hτj in Hτj'. injection Hτj' as <-.
      apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hck & _).
      pose proof (value_TyAt kc _ _ _ _ _ _ Hvk Hck) as HTk. simpl in HTk.
      replace (S (jj - 1)) with jj in HTk by lia. exact (TyAt_theta_eq Θc Θ (pos_extend ρ [MkKey K2 jj]) τj Hθc HTk). }
    rewrite Htc in HK2, Hj2, Hfac2, HLsN2, HLs2.
    split; [exists K2, jj, τs2; split_and!; done|].
    set (lsK := λ i, default Lu ((Lu :: Ls2) !! i)).
    assert (HlsK : ∀ i, i ≤ num_factored τs2 τ → (Lu :: Ls2) !! i = Some (lsK i)).
    { intros i' Hi. unfold lsK. destruct ((Lu :: Ls2) !! i') eqn:H; [done|]. apply lookup_ge_None in H. simpl in H. lia. }
    assert (HKN : ∀ i, i ≤ num_factored τs2 τ → MkLoc (lsK i) ρ ∈ Nc).
    { intros [|i'] Hi; [exact HdNc|]. apply (HLsN2 (S i')); [lia|lia|]. simpl. rewrite Nat.sub_0_r.
      pose proof (HlsK (S i') Hi) as H. simpl in H. exact H. }
    assert (HKC : ∀ k, 1 ≤ k → k ≤ num_factored τs2 τ → ∃ τk, τs2 !! (k - 1) = Some τk ∧
      Cc !! MkLoc (lsK k) ρ = Some (LAdvField (MkLoc (lsK (k - 1)) ρ) K2 k (MkLTy τk (MkLoc Lu (pos_extend ρ [MkKey K2 k]))))).
    { intros k Hk1 Hk2. destruct (Hfac2 k Hk1 Hk2) as (aj & aj1 & τk & Haj & Haj1 & Hτk & HCk).
      rewrite (HlsK k Hk2) in Haj. injection Haj as <-. rewrite (HlsK (k - 1) ltac:(lia)) in Haj1. injection Haj1 as <-.
      by exists τk. }
    assert (HnC : nodeC t c = Some Cc) by (unfold nodeC; by rewrite Hlc).
    assert (HBNc : BN t (MkBnd c SIn) = Nc) by (by rewrite (BN_data_in t c _ _ Hlc eq_refl)).
    (* the links [1 … j]: root entries, pending at the root input *)
    assert (Hlinks : ∀ k, k ≤ jj → MkLoc (lsK k) ρ ∈ ac_N Ω ∧
      (1 ≤ k → ∃ τk, τs2 !! (k - 1) = Some τk ∧
         C0 !! MkLoc (lsK k) ρ = Some (LAdvField (MkLoc (lsK (k - 1)) ρ) K2 k (MkLTy τk (MkLoc Lu (pos_extend ρ [MkKey K2 k])))))).
    { destruct (decide (Lu = L)) as [HLu|HLu].
      - (* B1: [K] is [J] (the Preliminary); its links are [J]'s own, at the root's [C] and [N] *)
        assert (Hc0 : c = pJ).
        { apply (ccb_prelim Sb c HS HJin); [|done]. rewrite <-(cw_loc_eta l), <-HLu. by do 16 eexists. }
        subst c.
        assert (HCc : Cc = C0).
        { rewrite <-HCJ. pose proof (nodeC_label t pJ _ HJ) as H2. cbn [lconcl] in H2. rewrite JC_exp, HnC in H2.
          by injection H2. }
        assert (HNc : Nc = ac_N Ω) by (rewrite <-HNJ, <-HBNc; by rewrite (BN_data_in t pJ _ _ HJ eq_refl)).
        intros k Hk. split; [rewrite <-HNc; apply HKN; lia|]. intros Hk1. rewrite <-HCc. apply HKC; lia.
      - (* B3: by induction; a link recorded only by an enclosing letloc is refuted *)
        pose proof (rootU_free t Θ G Ω e τ̂ Ω' Hv Hcc Hc ccb_sc _ HU) as HfLu. simpl in HfLu.
        destruct (rule_data_more _ _ _ _ _ _ _ _ _ _ _ Hrc) as (HnlK & _). simpl in HnlK.
        assert (Hnl0 : ¬ InFieldLinks C0 (MkLoc Lu ρ)).
        { intros (l1 & K1 & k1 & t1 & H1). apply HnlK. exists l1, K1, k1, t1.
          exact (cenv_mono c t C0 Cc Hv (rb_JC t Θ G Ω e τ̂ Ω' Hc) HnC _ _ H1). }
        destruct (entry_front_entry t Θ G Ω e τ̂ Ω' Hv Hc St M ccb_nur pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ HCJ HAJ
          HNJ HUJ) as (Ee & HEe).
        assert (HBc : HasBnd t c) by (apply (HasBnd_nonval t c _ _ Hv Hlc eq_refl); by intros ? ?).
        set (Q := λ k, FreeAtom t (lsK k) ∧ MkLoc (lsK k) ρ ∈ ac_N Ω ∧
          (1 ≤ k → ∃ τk, τs2 !! (k - 1) = Some τk ∧
             C0 !! MkLoc (lsK k) ρ = Some (LAdvField (MkLoc (lsK (k - 1)) ρ) K2 k (MkLTy τk (MkLoc Lu (pos_extend ρ [MkKey K2 k])))))).
        assert (HQ : ∀ k, k ≤ jj → ∀ i', i' ≤ k → Q i').
        { induction k as [|k IH]; intros Hk i' Hi'.
          { assert (i' = 0) as -> by lia. split_and!; [exact HfLu|exact HdN|lia]. }
          destruct (decide (i' ≤ k)) as [Hik|Hik]; [apply IH; lia|]. assert (i' = S k) as -> by lia.
          destruct (IH ltac:(lia) k ltac:(lia)) as (Hfk & HNk & _).
          destruct (HKC (S k) ltac:(lia) ltac:(lia)) as (τk & Hτk & HCk). simpl in HCk. rewrite Nat.sub_0_r in HCk.
          destruct (cenv_decomp (DD := DD) (FD := FD) c t C0 Cc Hv (rb_JC t Θ G Ω e τ̂ Ω' Hc) HnC _ _ HCk)
            as [Hroot0|(a0 & rr & labL & Hca & HlL & HeL)].
          2: { (* a T-LetLoc-Advance-Field enclosing [K] records it: impossible *)
            exfalso.
            destruct (letloc_field_obs t a0 labL _ _ _ _ _ Hv HlL HeL) as (_ & Θa & Ga & Ωa & τa & Ωa' & HJa & Hoa).
            simpl in Hoa.
            assert (HBa : HasBnd t a0).
            { unfold letloc_entry in HeL. destruct (Nursery.is_letloc_rule (lrule labL)); [|done].
              destruct (lconcl labL) as [jL| | |] eqn:HjL; try done.
              apply (HasBnd_nonval t a0 labL jL Hv HlL HjL). intros v Hve. by rewrite Hve in HeL. }
            pose proof (proj1 (sandwich t Hv Hcc ccb_E (MkBnd a0 SIn) HBa)) as Hfla.
            destruct (lem_entry_follows_core (DD := DD) (FD := FD) t _ _ ρ Ee Hv ccb_EP Hfla
              ltac:(rewrite (cb_BA t Θ G Ω e τ̂ Ω' Hc), (cb_theta t Θ G Ω e τ̂ Ω' Hc); exact HEe)) as (l'' & Ho'' & Hseq' & _).
            assert (Hoa' : ObsAt DD (judg_theta (tconcl t)) (BA t (MkBnd a0 SIn)) ρ (OLoc (MkLoc (lsK k) ρ))).
            { unfold BA. simpl. rewrite HJa. simpl. rewrite (cb_theta t Θ G Ω e τ̂ Ω' Hc).
              destruct (nodeJ_theta t a0 _ _ _ _ _ HJa) as (labA & HlA & HθA).
              pose proof (ccb_theta a0 labA HlA) as HθA'. rewrite HθA in HθA'.
              exact (ObsAt_theta Θa Θ _ _ _ HθA' Hoa). }
            pose proof (Observe_functional _ _ _ _ _ Ho'' Hoa') as Hl''. injection Hl'' as ->.
            apply rtc_inv_r in Hseq' as [Heq|(x & _ & Hst)].
            - (* no replacement: the root entry at [ρ] is [L^K_k] itself *)
              destruct ccb_facts as (_ & _ & _ & _ & _ & _ & _ & _ & _ & HAp & HA0 & HLsU).
              destruct (decide (p = 0)) as [Hp0|Hp0].
              + destruct (HA0 Hp0) as (a & Ha & Ho & _).
                assert (Ee = MkLoc a ρ) as HEa by (by injection (Observe_functional _ _ _ _ _ HEe Ho)).
                assert (HKr : ∀ q, q ≤ k → ChainRoot C0 (MkLoc (lsK q) ρ) (MkLoc Lu ρ)).
                { induction q as [|q IHi]; intros Hq; [by apply CR_base|].
                  destruct (IH ltac:(lia) (S q) ltac:(lia)) as (_ & _ & Hent).
                  destruct (Hent ltac:(lia)) as (τi & _ & Hci). simpl in Hci. rewrite Nat.sub_0_r in Hci.
                  eapply CR_step; [exact Hci|done|]. apply IHi. lia. }
                assert (Hjr : ChainRoot C0 (MkLoc (lsK k) ρ) l)
                  by (rewrite <-Heq, HEa; exact (ccb_jroot m a ltac:(lia) Ha)).
                pose proof (ChainRoot_functional _ _ _ _ (HKr k ltac:(lia)) Hjr) as HLl.
                apply HLu. by rewrite <-HLl.
              + destruct (HAp ltac:(lia)) as (a & Ha & Ho).
                assert (Ee = MkLoc a ρ) as HEa by (by injection (Observe_functional _ _ _ _ _ HEe Ho)).
                apply (ccb_disj (MkLoc (lsK k) ρ)); [rewrite Heq in HEa; rewrite HEa; exact (HLsU _ _ Ha)|exact HNk].
            - destruct Hst as (_ & _ & p1 & lab1 & v & Hl1 & _ & Hsf & _ & Hg1 & Hfv).
              destruct lab1 as [r1 [j1| | |]]; unfold StepFacts in Hsf; simpl in Hsf; try done.
              destruct (ej_e j1) as [| | | | | lb le1 e1 |] eqn:He1; destruct r1; simpl in Hsf; try done.
              1: { destruct Hsf as (_ & _ & Hout1 & _).
                assert (Hrn : rname_at t p1 = Some NDataR) by (unfold rname_at; by rewrite Hl1).
                pose proof (Gen_from_in_data t p1 v Hg1 Hrn) as ->.
                assert (HBo : BN t (MkBnd p1 SOut) = ac_N (ej_out j1))
                  by (unfold BN; simpl; by rewrite (nodeJ_label t p1 _ _ Hl1 eq_refl)).
                assert (Hac : Flow t (MkBnd a0 SIn) (MkBnd c SIn))
                  by exact (proj1 (sandwich_at t a0 (MkBnd c SIn) Hv Hcc HBa HBc ltac:(rewrite Hca; by eexists))).
                apply (free_not_reenter t Hv (MkLoc (lsK k) ρ) _ _ Hfk (Flow_trans _ _ _ _ Hfv Hac)); [by rewrite HBo|].
                rewrite HBNc. apply HKN. lia. }
              all: destruct Hsf as [Ha _];
                exact (Hfk p1 _ _ (LetlocAt_of_label t p1 _ j1 _ _ _ Hl1 eq_refl eq_refl He1) (eq_sym Ha)). }
          (* the link is a root entry *)
          assert (HfK1 : FreeAtom t (lsK (S k)))
            by (apply (rootC_free t Θ G Ω e τ̂ Ω' Hv Hc); exact (key_in_names _ _ _ Hroot0)).
          split_and!.
          - exact HfK1.
          - apply (free_pending_root t Θ G Ω e τ̂ Ω' Hv Hcc Hc (MkLoc (lsK (S k)) ρ) (MkBnd c SIn) HfK1 HBc).
            rewrite HBNc. apply HKN. lia.
          - intros _. exists τk. replace (S k - 1) with k in * by lia. split; [exact Hτk|exact Hroot0]. }
        intros k Hk. destruct (HQ k Hk k ltac:(lia)) as (_ & HNk & Hent). split; [done|exact Hent]. }
    destruct (Hlinks jj ltac:(lia)) as (HjN & Hjent). destruct (Hjent Hj1) as (τj' & Hτj' & HCj).
    rewrite Hτj in Hτj'. injection Hτj' as <-.
    destruct (ccb_tail i CF Lu K2 jj lsK τj Hcl Hj1 eq_refl HdN HU
      ltac:(intros k Hk1 Hk2; destruct (Hlinks k Hk2) as (_ & Hk); destruct (Hk Hk1) as (τk & _ & Hck); by exists τk)
      HCj HjN HTj) as (cx & ce & fc & Hcx & Hce & Hfc & Hτκ & Hb).
    exists τj, cx, ce, fc. split_and!; try done.
    - destruct (Hb [] (PathOf_nil _ _)) as (a & b & Ha & Hb' & Hab).
      exists b. split; [done|]. destruct (vwf_curle _ _ _ _ _ Hce) as [_ Hlt].
      unfold root_at in Ha. simpl in Ha. injection Ha as <-. lia.
  Qed.

  (** The same three conclusions at every witness: every resolution of the
      consumable, every end of its traversal, and every result cursor of
      [J] over [S''] (lem:vwf-fun (1), resolution being functional). *)
  Corollary constructor_claim_below_all i CF π'' Lu :
    MRes DD Θ M l (CMk i CF) → PathOf DD τ π'' → π'' ≠ [] → MkLoc Lu (pos_extend ρ π'') ∈ ac_U Ω →
    (∃ K2 jj τs2, π'' = [MkKey K2 jj] ∧ InCtors DD τ K2 τs2 ∧ 1 ≤ jj ∧ jj ≤ num_factored τs2 τ) ∧
    (∀ cx fc iκ, MRes DD Θ M (MkLoc Lu (pos_extend ρ π'')) cx → VWF DD (S'' i) ρ (CMk i CF) τ fc →
       root_at fc π'' = Some iκ → cur_idx cx < iκ) ∧
    (∀ ce fc, EndOf DD Θ St M (MkLoc Lu (pos_extend ρ π'')) ce → VWF DD (S'' i) ρ (CMk i CF) τ fc →
       ∀ τκ πe, TypeAt DD τ π'' τκ → PathOf DD τκ πe →
         ∃ a b, root_at ce πe = Some a ∧ root_at fc (π'' ++ πe) = Some b ∧ a ≤ b).
  Proof.
    intros Hcl Hπ Hne HU.
    destruct (lem_constructor_claim_below i CF π'' Lu Hcl Hπ Hne HU)
      as (H1 & τκ & cx & ce & fc & Hτκ & HTκ & Hcx & Hce & Hfc & (iκ & Hiκ & Hlt) & Hb).
    destruct (chain_walk_append t Θ Ω Hv St M HM ccb_nur pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ HNJ i CF Hwl Hcl)
      as (_ & _ & Hwl'' & _).
    assert (Huniq : ∀ fc', VWF DD (S'' i) ρ (CMk i CF) τ fc' → fc' = fc)
      by (intros fc' Hfc'; exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ Hwf (proj2 Hwl'') Hfc' Hfc)).
    split_and!; [done| |].
    - intros cx' fc' iκ' Hcx' Hfc' Hiκ'. rewrite (MRes_functional _ _ _ _ (proj2 HM) Hcx' Hcx).
      rewrite (Huniq fc' Hfc'), Hiκ in Hiκ'. injection Hiκ' as <-. done.
    - intros ce' fc' (c1 & τ1 & Hc1 & HT1 & HV1) Hfc' τκ' πe Hτκ' Hπe.
      rewrite (MRes_functional _ _ _ _ (proj2 HM) Hc1 Hcx) in HV1.
      assert (τ1 = τκ) as -> by (eapply TyAt_functional; [exact HT1|exact HTκ]).
      rewrite (lem_vwf_fun_functional_VWF _ _ _ _ _ _ Hwf ccb_wo HV1 Hce), (Huniq fc' Hfc').
      rewrite (TypeAt_functional _ _ _ _ Hτκ' Hτκ) in Hπe. exact (Hb πe Hπe).
  Qed.
End ccb.
