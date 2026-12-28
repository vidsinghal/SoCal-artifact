(** * lem:chain-walk and lem:entry-front-identity: the constructor's own traversal

    The Rocq counterparts of Lean's [lem_chain_walk], [lem_chain_walk_setup]
    ([Results/ChainWalk.lean], [Results/ChainWalkSetup.lean]) and
    [lem_entry_front_identity] ([Results/EntryFrontIdentity.lean]).

    The setting is the source's: an expression derivation [D] at [Θ], the
    location map [M] of its sort, the store [S] a write log at the allocated
    positions where needed, clauses swf:constraints, swf:nursery and
    swf:claims-walk at [D]'s own input components, and a T-DataConstructor
    node [J] of [D], at address [pJ], whose input components are [D]'s. No
    other store clause, no configuration well-formedness and no preservation
    result is assumed.

    [J] is read at its own [Θ_J], which extends [D]'s root [Θ]
    ([theta_grows]). The two agree at the destination's region, the root
    reading [Θ] there because [M] resolves the destination ([cw_theta]); a
    T-DataConstructor reads [Θ] at that region alone. The rule data are the
    node label's own: the field types [τs], the chain atoms [Ls]
    ([L_1 … L_m]) and the child atoms [Ls'] ([L'_0 … L'_{p-1}]).

    - [chain_walk_dest]: [M(L^{R.π}) = ⟨i⟩ CF] exists and is unique, and
      the cell [R.π[i]] is unwritten.
    - [chain_walk_append]: [S'' = S · (R.π[i], K)] is a write log at the
      allocated positions, extends [S] at an unwritten address, and gives
      the new event stamp [Cells(S)].
    - [chain_walk_tree]: a valid VWF-Data tree at [S''] from [⟨i⟩ CF] at
      [typeAt(τ_R, π)], invalid at [S], whose instance reads [K], [τs] and
      the counts [m], [p], whose sequences are [M] at [J]'s chain and child
      locations, and whose ordered children, valid at [S], are the factored
      traversals [swf:constraints] realizes, then the self-recursive ones
      ([ChainTree]).
    - [lem_chain_walk]: the lemma as stated, with the setup.
    - [lem_entry_front_identity]: at [E = A(R.π)], a frontier witness
      exists, and at every frontier witness the result cursor and the
      frontier have the same projection, both defined, at every non-empty
      path of [typeAt(τ_R, π)].
    - [entry_front_root]: the root separately. Where [p = 0] the result's
      root index is one past the frontier's, with the same entries; where
      [p > 0] the two cursors are equal. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Store Results.Store Syntax Envs Results.Envs
  Resolve Results.Resolve Traversal Results.Traversal Results.VWFMeta Deriv Results.Deriv Typing Results.Typing
  Coherent Results.Coherent Alloc Results.Alloc Results.AllocDomain Results.OutputAtoms Results.ClaimFlow.

(** ** Assembling a VWF-Data node *)

Section assemble.
  Context {DD : Decls}.

  (** A rule instance with its [m] factored children, then its [p]
      self-recursive ones, each valid and concluding its premise, is a
      valid node. *)
  Lemma assemble_valid St r facs selfs :
    InstOK DD St r → length facs = vi_m r → length selfs = vi_p r →
    (∀ j k, facs !! j = Some k → Valid DD St k ∧ fac_premise r j = Some (vconcl k)) →
    (∀ j k, selfs !! j = Some k → Valid DD St k ∧ self_premise r j = Some (vconcl k)) →
    Valid DD St (VNode r (facs ++ selfs)).
  Proof.
    intros Hok Hlf Hls Hf Hs. constructor; [done| |].
    - apply list_eq. intros j. rewrite list_lookup_fmap.
      destruct (decide (j < vi_m r)) as [Hj|Hj].
      + rewrite lookup_app_l, premises_lookup_fac by lia.
        destruct (facs !! j) as [k|] eqn:Hk; [|apply lookup_ge_None in Hk; lia].
        simpl. by destruct (Hf j k Hk) as [_ ->].
      + rewrite lookup_app_r by lia. rewrite Hlf.
        destruct (decide (j < vi_m r + vi_p r)) as [Hj'|Hj'].
        * assert (Hpl : premises r !! j = Some (self_premise r (j - vi_m r))).
          { replace j with (vi_m r + (j - vi_m r)) at 1 by lia. apply premises_lookup_self. lia. }
          rewrite Hpl. destruct (selfs !! (j - vi_m r)) as [k|] eqn:Hk; [|apply lookup_ge_None in Hk; lia].
          simpl. by destruct (Hs _ k Hk) as [_ ->].
        * rewrite lookup_ge_None_2 by lia. symmetry. apply lookup_ge_None_2. rewrite length_premises. lia.
    - intros k [Hk|Hk]%elem_of_app; apply elem_of_list_lookup in Hk as [j Hj]; [by apply (Hf j)|by apply (Hs j)].
  Qed.
End assemble.

(** ** The constructor's traversal, described *)

(** The instance [r] with children [kids] is the one lem:chain-walk builds
    for a T-DataConstructor at [L^ρ] building [K] at [τ] with field types
    [τs], chain atoms [Ls] and child atoms [Ls'], from [⟨i⟩ CF]:
    - its data are the rule's: [ρ], [i], [CF], [τ], [K], [τs], [n], [m],
      [p];
    - [d_j = M(L_j^ρ)] for [L_0 = L] and the chain atoms, and
      [f_t = M(L'^ρ_t)] for the child atoms;
    - its children are its [m] factored traversals, then its [p]
      self-recursive ones, each valid at the old store [St] and concluding
      its premise, in order;
    - its end cursor: [tagNext(M(L_m^ρ))] where [p = 0], and the end of a
      traversal at [St] from [M(L'^ρ_{p-1})] at [τ] where [p > 0]. *)
Definition ChainNode (DD : Decls) (Θ : Theta) (M : MEnv) (St : Store) (ρ : Pos) (i : nat) (CF : gmap Key cursor)
    (τ : Ty) (K : Con) (τs : list Ty) (L : Atom) (Ls Ls' : list Atom) (r : vinst) (kids : list vtree) : Prop :=
  vi_pos r = ρ ∧ vi_i r = i ∧ vi_CF r = CF ∧ vi_ty r = τ ∧ vi_con r = K ∧ vi_fields r = τs ∧
  vi_n r = length τs ∧ vi_m r = num_factored τs τ ∧ vi_p r = length τs - num_factored τs τ ∧
  length (vi_d r) = S (num_factored τs τ) ∧
  (∀ j a, (L :: Ls) !! j = Some a → ∃ dj, vi_d r !! j = Some dj ∧ MRes DD Θ M (MkLoc a ρ) dj) ∧
  length (vi_f r) = S (length τs - num_factored τs τ) ∧
  (∀ k a, Ls' !! k = Some a → ∃ fk, vi_f r !! k = Some fk ∧ MRes DD Θ M (MkLoc a ρ) fk) ∧
  (∃ facs selfs, kids = facs ++ selfs ∧ length facs = num_factored τs τ ∧
     length selfs = length τs - num_factored τs τ ∧
     (∀ j k, facs !! j = Some k → Valid DD St k ∧ fac_premise r j = Some (vconcl k)) ∧
     (∀ k s, selfs !! k = Some s → Valid DD St s ∧ self_premise r k = Some (vconcl s))) ∧
  (length τs - num_factored τs τ = 0 → ∃ am dm, (L :: Ls) !! num_factored τs τ = Some am ∧
     MRes DD Θ M (MkLoc am ρ) dm ∧ vi_out r = tag_next dm) ∧
  (0 < length τs - num_factored τs τ → ∃ a c0, Ls' !! (length τs - num_factored τs τ - 1) = Some a ∧
     MRes DD Θ M (MkLoc a ρ) c0 ∧ VWF DD St ρ c0 τ (vi_out r)).

Definition ChainTree DD Θ M St ρ i CF τ K τs L Ls Ls' (tr : vtree) : Prop :=
  ChainNode DD Θ M St ρ i CF τ K τs L Ls Ls' (vt_inst tr) (vt_kids tr).

(** The children of such a tree stay valid across any extension of the old
    store at unwritten addresses, by lem:vwf-fun (2)'s tree form. *)
Lemma chain_tree_kids {DD} Θ M St St' ρ i CF τ K τs L Ls Ls' tr :
  ChainTree DD Θ M St ρ i CF τ K τs L Ls Ls' tr → Extends St St' → WriteOnce St' →
  ∀ k, k ∈ vt_kids tr → Valid DD St k ∧ Valid DD St' k.
Proof.
  intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (facs & selfs & -> & _ & _ & Hf & Hs) & _) Hext Hwo k Hk.
  assert (Valid DD St k) as Hv.
  { apply elem_of_app in Hk as [Hk|Hk]; apply elem_of_list_lookup in Hk as [j Hj]; [by apply (Hf j)|by apply (Hs j)]. }
  split; [done|]. by eapply Valid_extend.
Qed.

(** ** T-DataConstructor's conditions, read *)

Lemma rule_data_inv {DD} Θ G Ω K l args t Ω' τs Ls Ls' :
  Rule_Data DD τs Ls Ls' (MkEJ Θ G Ω (EData K l args) t Ω') →
  let ρ := loc_pos l in let L := loc_atom l in let τ := lty_ty t in
  let m := num_factored τs τ in let p := length τs - m in
  InCtors DD τ K τs ∧ TyAt DD Θ ρ τ ∧ length args = length τs ∧ length Ls = m ∧ length Ls' = p ∧
  (∀ jj, 1 ≤ jj → jj ≤ m →
     ∃ aj aj1 τj, (L :: Ls) !! jj = Some aj ∧ (L :: Ls) !! (jj - 1) = Some aj1 ∧ τs !! (jj - 1) = Some τj ∧
       tc_C G !! MkLoc aj ρ = Some (LAdvField (MkLoc aj1 ρ) K jj (MkLTy τj (MkLoc L (pos_extend ρ [MkKey K jj]))))) ∧
  (p > 0 → ∃ a0 am, Ls' !! 0 = Some a0 ∧ (L :: Ls) !! m = Some am ∧
     tc_C G !! MkLoc a0 ρ = Some (LAdvTags (MkLoc am ρ) K)) ∧
  (∀ k, 1 ≤ k → k ≤ p - 1 → ∃ ak ak1, Ls' !! k = Some ak ∧ Ls' !! (k - 1) = Some ak1 ∧
     tc_C G !! MkLoc ak ρ = Some (LAfter (MkLTy τ (MkLoc ak1 ρ)))) ∧
  l ∈ ac_N Ω ∧
  (∀ jj a, 1 ≤ jj → jj ≤ m → Ls !! (jj - 1) = Some a → MkLoc a ρ ∈ ac_N Ω) ∧
  (p > 0 → ∃ a, Ls' !! (p - 1) = Some a ∧ ObsAt DD Θ (ac_A Ω) ρ (OLoc (MkLoc a ρ))) ∧
  (p = 0 → ∃ a, (L :: Ls) !! m = Some a ∧ ObsAt DD Θ (ac_A Ω) ρ (OLoc (MkLoc a ρ)) ∧ MkLoc a ρ ∈ ac_N Ω) ∧
  (∀ tt a, Ls' !! tt = Some a → MkLoc a ρ ∈ ac_U Ω).
Proof.
  destruct G as [Γ Σ C], Ω as [A N U], Ω' as [A' N' U']. simpl.
  intros (_ & HK & HT & Hlen & HLs & HLs' & Hfac & Htags & Hafter & HlN & _ & HLsN & _ & HAp & HA0 & _ & HLsU & _).
  rewrite Hlen in HLs', Htags, Hafter, HAp, HA0. split_and!; done.
Qed.

Lemma cw_loc_eta l : MkLoc (loc_atom l) (loc_pos l) = l.
Proof. by destruct l. Qed.

(** An observation reads [Θ] only at its own region. *)
Lemma ObsAt_theta {DD} Θ1 Θ2 A ρ o :
  Θ1 !! pos_region ρ = Θ2 !! pos_region ρ → ObsAt DD Θ1 A ρ o → ObsAt DD Θ2 A ρ o.
Proof. intros H. unfold ObsAt, Observe. by rewrite H. Qed.

Lemma TyAt_theta_eq {DD} Θ1 Θ2 ρ τ : Θ1 !! pos_region ρ = Θ2 !! pos_region ρ → TyAt DD Θ1 ρ τ → TyAt DD Θ2 ρ τ.
Proof. intros H. unfold TyAt. by rewrite H. Qed.

(** ** lem:chain-walk *)

Section chain_walk.
  Context {DD : Decls} {FD : list FunDecl}.
  (** The derivation [D] and the runtime state. *)
  Context (D : rtree TLabel) (Θ : Theta) (G : TyCtx) (Ω : AlCtx) (e : Expr) (τ̂ : LTy) (Ω' : AlCtx).
  Context (HvD : TValid DD FD D) (HcD : tconcl D = JExp (MkEJ Θ G Ω e τ̂ Ω')).
  Context (St : Store) (M : MEnv) (HM : MWF DD Θ M)
    (Hcr : CReal DD Θ St (tc_C G) M) (Hnur : Nursery DD Θ St M (ac_N Ω)) (Hwalk : ClaimsWalk DD Θ St M (ac_U Ω)).
  (** The T-DataConstructor node [J] at [pJ], its inputs [D]'s. *)
  Context (pJ : NodeAddr) (τs : list Ty) (Ls Ls' : list Atom) (ΘJ : Theta) (GJ : TyCtx) (ΩJ : AlCtx)
    (K : Con) (l : Loc) (args : list Val) (t : LTy) (ΩJ' : AlCtx).
  Context (HJ : label_at D pJ = Some (MkTLabel (RData τs Ls Ls') (JExp (MkEJ ΘJ GJ ΩJ (EData K l args) t ΩJ'))))
    (HCJ : tc_C GJ = tc_C G) (HAJ : AEnvEq (ac_A ΩJ) (ac_A Ω)) (HNJ : ac_N ΩJ = ac_N Ω) (HUJ : ac_U ΩJ = ac_U Ω).

  Local Notation ρ := (loc_pos l).
  Local Notation L := (loc_atom l).
  Local Notation τ := (lty_ty t).
  Local Notation m := (num_factored τs (lty_ty t)).
  Local Notation p := (length τs - num_factored τs (lty_ty t)).
  Local Notation S'' i := (snoc St (MkAddr (loc_pos l) i) K).

  (** [J] is an instance of its own rule. *)
  Lemma cw_rule : Rule_Data DD τs Ls Ls' (MkEJ ΘJ GJ ΩJ (EData K l args) t ΩJ').
  Proof.
    pose proof HJ as Hl. unfold label_at in Hl. destruct (subtree_at D pJ) as [s|] eqn:Hs; [|done].
    injection Hl as Hl. pose proof (TValid_subtree _ _ _ HvD Hs) as Hv. destruct s as [lab ks].
    simpl in Hl. subst lab. exact (TValid_RuleConcl _ _ Hv).
  Qed.

  Lemma cw_dest : l ∈ ac_N Ω.
  Proof. rewrite <-HNJ. apply (rule_data_inv _ _ _ _ _ _ _ _ _ _ _ cw_rule). Qed.

  (** [Θ_J] agrees with the root's [Θ] at the destination's region: the
      root's [Θ] is defined there, [M] resolving the destination. *)
  Lemma cw_theta : ΘJ !! pos_region ρ = Θ !! pos_region ρ.
  Proof.
    assert (Hsub : Θ ⊆ ΘJ).
    { pose proof (theta_grows (DD := DD) (FD := FD) D pJ _ HvD ltac:(by rewrite HcD) HJ) as H.
      by rewrite HcD in H. }
    destruct (Hnur l cw_dest) as (c & (π0 & π1 & τR & τ0 & c0 & _ & _ & HR & _) & _).
    rewrite HR. by eapply lookup_weaken.
  Qed.

  (** [J]'s conditions, at [D]'s components and [D]'s [Θ]. *)
  Lemma cw_facts :
    InCtors DD τ K τs ∧ TyAt DD Θ ρ τ ∧ length Ls = m ∧ length Ls' = p ∧
    (∀ jj, 1 ≤ jj → jj ≤ m →
       ∃ aj aj1 τj, (L :: Ls) !! jj = Some aj ∧ (L :: Ls) !! (jj - 1) = Some aj1 ∧ τs !! (jj - 1) = Some τj ∧
         tc_C G !! MkLoc aj ρ = Some (LAdvField (MkLoc aj1 ρ) K jj (MkLTy τj (MkLoc L (pos_extend ρ [MkKey K jj]))))) ∧
    (p > 0 → ∃ a0 am, Ls' !! 0 = Some a0 ∧ (L :: Ls) !! m = Some am ∧
       tc_C G !! MkLoc a0 ρ = Some (LAdvTags (MkLoc am ρ) K)) ∧
    (∀ k, 1 ≤ k → k ≤ p - 1 → ∃ ak ak1, Ls' !! k = Some ak ∧ Ls' !! (k - 1) = Some ak1 ∧
       tc_C G !! MkLoc ak ρ = Some (LAfter (MkLTy τ (MkLoc ak1 ρ)))) ∧
    l ∈ ac_N Ω ∧
    (∀ jj a, 1 ≤ jj → jj ≤ m → Ls !! (jj - 1) = Some a → MkLoc a ρ ∈ ac_N Ω) ∧
    (p > 0 → ∃ a, Ls' !! (p - 1) = Some a ∧ ObsAt DD Θ (ac_A Ω) ρ (OLoc (MkLoc a ρ))) ∧
    (p = 0 → ∃ a, (L :: Ls) !! m = Some a ∧ ObsAt DD Θ (ac_A Ω) ρ (OLoc (MkLoc a ρ)) ∧ MkLoc a ρ ∈ ac_N Ω) ∧
    (∀ tt a, Ls' !! tt = Some a → MkLoc a ρ ∈ ac_U Ω).
  Proof.
    destruct (rule_data_inv _ _ _ _ _ _ _ _ _ _ _ cw_rule)
      as (HK & HT & _ & HLs & HLs' & Hfac & Htags & Hafter & HlN & HLsN & HAp & HA0 & HLsU).
    rewrite HCJ in Hfac, Htags, Hafter. rewrite HNJ in HlN, HLsN, HA0. rewrite HUJ in HLsU.
    pose proof cw_theta as Hθ.
    assert (Hobs : ∀ o, ObsAt DD ΘJ (ac_A ΩJ) ρ o → ObsAt DD Θ (ac_A Ω) ρ o).
    { intros o Ho. apply (ObsAt_theta ΘJ); [done|]. unfold ObsAt in *. by apply (Observe_proper_1 (ac_A ΩJ)). }
    split_and!; try done.
    - by apply (TyAt_theta_eq ΘJ).
    - intros Hp. destruct (HAp Hp) as (a & Ha & Ho). eauto.
    - intros Hp. destruct (HA0 Hp) as (a & Ha & Ho & HaN). eauto.
  Qed.

  (** The destination's cursor and its unwritten root cell. *)
  Theorem chain_walk_dest :
    ∃ i CF, MRes DD Θ M l (CMk i CF) ∧ (∀ c, MRes DD Θ M l c → c = CMk i CF) ∧ i ∉ written_at St ρ.
  Proof.
    destruct (Hnur l cw_dest) as ([i CF] & Hc & Hun). exists i, CF. split_and!; [done| |done].
    intros c Hc'. eapply MRes_functional; [apply HM|done|done].
  Qed.

  (** The append the write-log conditions admit. *)
  Theorem chain_walk_append i CF :
    WLog (AllocPos DD Θ M) St → MRes DD Θ M l (CMk i CF) →
    i ∉ written_at St ρ ∧ AllocPos DD Θ M ρ ∧ WLog (AllocPos DD Θ M) (S'' i) ∧ Extends St (S'' i) ∧
    Stamp (S'' i) (MkAddr ρ i) (cells St) ∧ TagAt (S'' i) ρ i K.
  Proof.
    intros Hwl Hc.
    assert (Hun : i ∉ written_at St ρ).
    { destruct (Hnur l cw_dest) as (c & Hc' & Hun). by rewrite (MRes_functional _ _ _ _ (proj2 HM) Hc' Hc) in Hun. }
    assert (Hfresh : MkAddr ρ i ∉ addrs St) by (by rewrite <-written_at_spec).
    assert (Hal : AllocPos DD Θ M ρ) by (exists L, (CMk i CF); by rewrite cw_loc_eta).
    assert (Hwl'' : WLog (AllocPos DD Θ M) (S'' i)) by (apply WLog_snoc; split_and!; done).
    split_and!; try done.
    - by apply Extends_snoc.
    - apply Stamp_snoc_last.
    - split; [apply Hwl''|]. exists (length St). unfold snoc. rewrite lookup_app_r, Nat.sub_diag by lia. done.
  Qed.

  (** The VWF-Data tree. *)
  Theorem chain_walk_tree i CF :
    WLog (AllocPos DD Θ M) St → MRes DD Θ M l (CMk i CF) →
    ∃ tr, Valid DD (S'' i) tr ∧ vconcl tr = VJ ρ (CMk i CF) τ (vi_out (vt_inst tr)) ∧ ¬ Valid DD St tr ∧
      ChainTree DD Θ M St ρ i CF τ K τs L Ls Ls' tr.
  Proof.
    intros Hwl Hc.
    destruct (chain_walk_append i CF Hwl Hc) as (Hun & _ & Hwl'' & Hext & _ & Htag).
    destruct cw_facts as (HK & HTr & HLs & HLs' & Hfac & Htags & Hafter & HlN & HLsN & _ & _ & HLsU).
    destruct HM as [Hty Hu].
    assert (Hwo'' : WriteOnce (S'' i)) by apply Hwl''.
    (* the chain locations are pending *)
    assert (HchN : ∀ j a, (L :: Ls) !! j = Some a → MkLoc a ρ ∈ ac_N Ω).
    { intros [|j] a Hj; simpl in Hj.
      - injection Hj as <-. by rewrite cw_loc_eta.
      - apply (HLsN (S j) a); [lia| |by replace (S j - 1) with j by lia]. apply lookup_lt_Some in Hj. lia. }
    (* resolutions are cursors of [τ] *)
    assert (Hcur : ∀ a c, MRes DD Θ M (MkLoc a ρ) c → IsCursor DD τ c).
    { intros a c Hac. destruct (MRes_typed _ _ _ Hty Hac) as (τR & τ0 & HR & Ht0 & Hc0). simpl in *.
      assert (τ0 = τ) as -> by (eapply TyAt_functional; [by exists τR|exact HTr]). done. }
    (* d_0 … d_m *)
    destruct (finite_choice (S m) (λ j d, ∃ a, (L :: Ls) !! j = Some a ∧ MRes DD Θ M (MkLoc a ρ) d))
      as (ds & Hlds & Hds).
    { intros j Hj. destruct (lookup_lt_is_Some_2 (L :: Ls) j) as [a Ha]; [simpl; lia|].
      destruct (Hnur _ (HchN j a Ha)) as (d & Hd & _). by exists d, a. }
    assert (Hds' : ∀ j a, (L :: Ls) !! j = Some a → ∃ d, ds !! j = Some d ∧ MRes DD Θ M (MkLoc a ρ) d).
    { intros j a Ha. destruct (lookup_lt_is_Some_2 ds j) as [d Hd].
      { rewrite Hlds. apply lookup_lt_Some in Ha. simpl in Ha. lia. }
      destruct (Hds j d Hd) as (a' & Ha' & Hd'). rewrite Ha in Ha'. injection Ha' as <-. by exists d. }
    assert (Hd0 : ds !! 0 = Some (CMk i CF)).
    { destruct (Hds' 0 L eq_refl) as (d & Hd & Hdr). rewrite cw_loc_eta in Hdr.
      by rewrite Hd, (MRes_functional _ _ _ _ Hu Hdr Hc). }
    (* the factored fields: swf:constraints at each advanceField entry *)
    assert (Hstep : ∀ j, j < m → ∃ gk : cursor * vtree, ∃ dj τj cj, ds !! j = Some dj ∧ τs !! j = Some τj ∧
        cur_sub dj !! MkKey K (S j) = Some cj ∧ Valid DD St gk.2 ∧
        vconcl gk.2 = VJ (pos_child ρ (MkKey K (S j))) cj τj gk.1 ∧
        ds !! S j = Some (replace dj (MkKey K (S j)) gk.1)).
    { intros j Hj. destruct (Hfac (S j) ltac:(lia) ltac:(lia)) as (aj & aj1 & τj & Haj & Haj1 & Hτj & HC).
      replace (S j - 1) with j in Haj1, Hτj by lia.
      apply Hcr in HC. apply Realizes_Field_iff in HC as (_ & c & c' & cj & g & Hcres & Hc'res & Hpj & Hvwf & ->).
      destruct (Hds' _ _ Haj) as (dj1 & Hdj1 & Hdj1r). destruct (Hds' _ _ Haj1) as (dj & Hdj & Hdjr).
      assert (c' = dj) as -> by (eapply MRes_functional; eauto).
      assert (dj1 = replace dj (MkKey K (S j)) g) as -> by (eapply MRes_functional; eauto).
      apply tree_of_VWF in Hvwf as (tr & Htr & Hctr).
      exists (g, tr), dj, τj, cj. simpl. split_and!; try done. by rewrite <-proj_single. }
    destruct (finite_choice m (λ j gk, ∃ dj τj cj, ds !! j = Some dj ∧ τs !! j = Some τj ∧
        cur_sub dj !! MkKey K (S j) = Some cj ∧ Valid DD St gk.2 ∧
        vconcl gk.2 = VJ (pos_child ρ (MkKey K (S j))) cj τj gk.1 ∧
        ds !! S j = Some (replace dj (MkKey K (S j)) gk.1)) Hstep) as (gks & Hlg & Hgks).
    (* f_0 … f_{p-1}: M at the child locations *)
    destruct (finite_choice p (λ k f, ∃ a, Ls' !! k = Some a ∧ MRes DD Θ M (MkLoc a ρ) f)) as (fi & Hlfi & Hfi).
    { intros k Hk. destruct (lookup_lt_is_Some_2 Ls' k) as [a Ha]; [lia|].
      destruct (Hwalk _ (HLsU k a Ha)) as (f & Hf & _). by exists f, a. }
    assert (Hfi' : ∀ k a, Ls' !! k = Some a → ∃ f, fi !! k = Some f ∧ MRes DD Θ M (MkLoc a ρ) f).
    { intros k a Ha. destruct (lookup_lt_is_Some_2 fi k) as [f Hf].
      { rewrite Hlfi. apply lookup_lt_Some in Ha. lia. }
      destruct (Hfi k f Hf) as (a' & Ha' & Hf'). rewrite Ha in Ha'. injection Ha' as <-. by exists f. }
    destruct (lookup_lt_is_Some_2 (L :: Ls) m) as [am Ham]; [simpl; lia|].
    destruct (Hds' _ _ Ham) as (dm & Hdm & Hdmr).
    (* f_p: the tag advance alone, or the last child's own traversal (swf:claims-walk) *)
    assert (Hend : ∃ fend, (p = 0 ∧ fend = tag_next dm) ∨
      (0 < p ∧ ∃ a c0, Ls' !! (p - 1) = Some a ∧ MRes DD Θ M (MkLoc a ρ) c0 ∧ VWF DD St ρ c0 τ fend)).
    { destruct (decide (p = 0)) as [Hp0|Hp0]; [exists (tag_next dm); by left|].
      destruct (lookup_lt_is_Some_2 Ls' (p - 1)) as [a Ha]; [lia|].
      destruct (Hwalk _ (HLsU _ a Ha)) as (c0 & Hc0 & _ & τ' & c1 & HT' & Hv1). simpl in HT', Hv1.
      assert (τ' = τ) as -> by (eapply TyAt_functional; eauto).
      exists c1. right. split; [lia|]. by exists a, c0. }
    destruct Hend as (fend & Hend).
    set (fs := fi ++ [fend]).
    assert (Hfsp : fs !! p = Some fend).
    { unfold fs. rewrite lookup_app_r by lia. rewrite Hlfi, Nat.sub_diag. done. }
    (* f_0 = tagNext(d_m): swf:constraints at advanceTags, where p > 0 *)
    assert (Hf0 : fs !! 0 = Some (tag_next dm)).
    { destruct (decide (p = 0)) as [Hp0|Hp0].
      - destruct Hend as [[_ ->]|[? _]]; [|lia]. rewrite <-Hp0. exact Hfsp.
      - destruct (Htags ltac:(lia)) as (a0 & am' & Ha0 & Ham' & HC). rewrite Ham in Ham'. injection Ham' as <-.
        apply Hcr in HC. apply Realizes_Tags_iff in HC as (_ & c & c' & Hcr0 & Hcr1 & ->).
        destruct (Hfi' 0 a0 Ha0) as (f0 & Hf0 & Hf0r).
        unfold fs. rewrite lookup_app_l by lia. rewrite Hf0.
        rewrite (MRes_functional _ _ _ _ Hu Hf0r Hcr0). do 2 f_equal. eapply MRes_functional; eauto. }
    (* the self-recursive children: swf:constraints at after, then swf:claims-walk *)
    assert (Hself : ∀ k, k < p → ∃ s, ∃ fk fk1, fs !! k = Some fk ∧ fs !! S k = Some fk1 ∧
        Valid DD St s ∧ vconcl s = VJ ρ fk τ fk1).
    { intros k Hk.
      destruct (lookup_lt_is_Some_2 Ls' k) as [ak Hak]; [lia|].
      destruct (Hfi' k ak Hak) as (fk & Hfk & Hfkr).
      assert (Hfsk : fs !! k = Some fk) by (unfold fs; by rewrite lookup_app_l by lia).
      destruct (decide (S k < p)) as [Hk1|Hk1].
      - destruct (Hafter (S k) ltac:(lia) ltac:(lia)) as (ak1 & ak' & Hak1 & Hak' & HC).
        replace (S k - 1) with k in Hak' by lia. rewrite Hak in Hak'. injection Hak' as <-.
        apply Hcr in HC. apply Realizes_After_iff in HC as (_ & c & c' & Hc1 & Hc2 & Hv).
        destruct (Hfi' _ _ Hak1) as (fk1 & Hfk1 & Hfk1r).
        assert (c' = fk) as -> by (eapply MRes_functional; eauto).
        assert (c = fk1) as -> by (eapply MRes_functional; eauto).
        apply tree_of_VWF in Hv as (s & Hs & Hcs).
        exists s, fk, fk1. split_and!; [done| |done|exact Hcs]. unfold fs. by rewrite lookup_app_l by lia.
      - assert (Hkp : k = p - 1) by lia.
        destruct Hend as [[Hp0 _]|[_ (a & c0 & Ha & Hc0 & Hv)]]; [lia|].
        rewrite <-Hkp, Hak in Ha. injection Ha as <-.
        assert (c0 = fk) as -> by (eapply MRes_functional; eauto).
        apply tree_of_VWF in Hv as (s & Hs & Hcs).
        exists s, fk, fend. split_and!; [done| |done|done]. by replace (S k) with p by lia. }
    destruct (finite_choice p (λ k s, ∃ fk fk1, fs !! k = Some fk ∧ fs !! S k = Some fk1 ∧
        Valid DD St s ∧ vconcl s = VJ ρ fk τ fk1) Hself) as (selfs & Hls & Hselfs).
    (* the instance *)
    set (r := VInst ρ i CF τ K τs (length τs) m p ds (fst <$> gks) fs).
    set (facs := snd <$> gks).
    assert (Hout : vi_out r = fend) by (unfold vi_out, r; cbn [vi_f vi_p]; by rewrite Hfsp).
    assert (Hok : InstOK DD (S'' i) r).
    { unfold r. split; cbn [vi_pos vi_i vi_CF vi_ty vi_con vi_fields vi_n vi_m vi_p vi_d vi_g vi_f].
      - done.
      - done.
      - done.
      - done.
      - done.
      - done.
      - by rewrite length_fmap.
      - unfold fs. rewrite length_app, Hlfi. simpl. lia.
      - exact Hd0.
      - intros j dj gj Hdj Hgj. rewrite list_lookup_fmap in Hgj.
        destruct (gks !! j) as [gk|] eqn:Hgk; [|done]. injection Hgj as <-.
        destruct (Hgks j gk Hgk) as (dj' & _ & _ & Hdj' & _ & _ & _ & _ & Hstep').
        rewrite Hdj in Hdj'. injection Hdj' as <-. done.
      - intros dm' Hdm'. rewrite Hdm in Hdm'. injection Hdm' as <-. exact Hf0.
      - unfold vi_in. simpl. apply (Hcur L). by rewrite cw_loc_eta.
      - unfold vi_out. cbn [vi_f vi_p]. rewrite Hfsp. simpl.
        destruct Hend as [[_ ->]|[_ (a & c0 & _ & _ & Hv)]].
        + apply tag_next_IsCursor. by apply (Hcur am).
        + by apply VWF_sorts in Hv as [_ ?]. }
    (* its children *)
    assert (Hfacs : ∀ j k, facs !! j = Some k → Valid DD St k ∧ fac_premise r j = Some (vconcl k)).
    { intros j k Hk. unfold facs in Hk. rewrite list_lookup_fmap in Hk.
      destruct (gks !! j) as [gk|] eqn:Hgk; [|done]. injection Hk as <-.
      destruct (Hgks j gk Hgk) as (dj & τj & cj & Hdj & Hτj & Hcj & Hv & Hc' & _).
      split; [done|]. unfold fac_premise, r. cbn [vi_d vi_g vi_fields vi_con vi_pos].
      rewrite Hdj, list_lookup_fmap, Hgk, Hτj. simpl. rewrite Hcj. simpl. by rewrite Hc'. }
    assert (Hselfs' : ∀ k s, selfs !! k = Some s → Valid DD St s ∧ self_premise r k = Some (vconcl s)).
    { intros k s Hs. destruct (Hselfs k s Hs) as (fk & fk1 & Hfk & Hfk1 & Hv & Hc').
      split; [done|]. unfold self_premise, r. cbn [vi_f vi_pos vi_ty]. rewrite Hfk, Hfk1. simpl. by rewrite Hc'. }
    exists (VNode r (facs ++ selfs)). split_and!.
    - apply assemble_valid; [done|by unfold facs; rewrite length_fmap|done| |].
      + intros j k Hk. destruct (Hfacs j k Hk) as [Hv Hp]. split; [|done]. by eapply Valid_extend.
      + intros j k Hk. destruct (Hselfs' j k Hk) as [Hv Hp]. split; [|done]. by eapply Valid_extend.
    - done.
    - (* the root reads the new event, which [St] lacks *)
      intros Hv. apply Valid_inv in Hv as (Hok' & _).
      apply io_tag in Hok'. destruct Hok' as [_ Hlk]. apply Lookup_addrs in Hlk. simpl in Hlk.
      apply Hun. by apply written_at_spec.
    - unfold ChainTree, ChainNode, r. cbn [vt_inst vt_kids vi_pos vi_i vi_CF vi_ty vi_con vi_fields vi_n vi_m vi_p
        vi_d vi_f]. fold r. split_and!; try done.
      + unfold fs. rewrite length_app, Hlfi. simpl. lia.
      + intros k a Ha. destruct (Hfi' k a Ha) as (f & Hf & Hfr). exists f. split; [|done].
        unfold fs. rewrite lookup_app_l; [done|]. rewrite Hlfi. rewrite <-HLs'. by eapply lookup_lt_Some.
      + exists facs, selfs. split_and!; try done. by unfold facs; rewrite length_fmap.
      + intros Hp0. exists am, dm. split_and!; [done|done|]. rewrite Hout.
        by destruct Hend as [[_ ->]|[? _]]; [|lia].
      + intros Hp0. rewrite Hout. by destruct Hend as [[? _]|[_ Hx]]; [lia|].
  Qed.

  (** lem:chain-walk, with its setup: the destination's resolution and
      cell, the append, and the VWF-Data instance over [S''] it makes, as a
      judgment and as the described tree. *)
  Theorem lem_chain_walk i CF :
    WLog (AllocPos DD Θ M) St → MRes DD Θ M l (CMk i CF) →
    TyAt DD Θ ρ τ ∧ i ∉ written_at St ρ ∧ AllocPos DD Θ M ρ ∧ WLog (AllocPos DD Θ M) (S'' i) ∧
    Extends St (S'' i) ∧ Stamp (S'' i) (MkAddr ρ i) (cells St) ∧
    ∃ c tr, VWF DD (S'' i) ρ (CMk i CF) τ c ∧ Valid DD (S'' i) tr ∧ vconcl tr = VJ ρ (CMk i CF) τ c ∧
      ¬ Valid DD St tr ∧ ChainTree DD Θ M St ρ i CF τ K τs L Ls Ls' tr.
  Proof.
    intros Hwl Hc.
    destruct (chain_walk_append i CF Hwl Hc) as (Hun & Hal & Hwl'' & Hext & Hst & _).
    destruct (chain_walk_tree i CF Hwl Hc) as (tr & Hv & Hct & Hnv & Htr).
    split_and!; try done; [apply cw_facts|].
    exists (vi_out (vt_inst tr)), tr. split_and!; try done.
    pose proof (VWF_of_tree _ _ Hv) as H. by rewrite Hct in H.
  Qed.

  (** ** lem:entry-front-identity *)

  (** The two source cases, at [E = A(R.π)]: the end cursor is unique at
      [S''], and a frontier of [E] exists. Where [p = 0], [E] is the last
      chain location, pending, and every frontier is [M(E)], the end being
      [tagNext(M(E))]; where [p > 0], [E] is the last child location,
      consumable, so not pending, and every frontier is the end itself. *)
  Lemma entry_front_cases i CF E :
    WfDecl DD → WLog (AllocPos DD Θ M) St → MRes DD Θ M l (CMk i CF) →
    ObsAt DD Θ (ac_A Ω) ρ (OLoc E) →
    ∃ fc0, VWF DD (S'' i) ρ (CMk i CF) τ fc0 ∧ (∀ fc, VWF DD (S'' i) ρ (CMk i CF) τ fc → fc = fc0) ∧
      (∃ cf, Front DD Θ St M (ac_N Ω) E cf) ∧
      (p = 0 → ∃ dm, MRes DD Θ M E dm ∧ E ∈ ac_N Ω ∧ fc0 = tag_next dm ∧
         ∀ cf, Front DD Θ St M (ac_N Ω) E cf → cf = dm) ∧
      (0 < p → E ∉ ac_N Ω ∧ ∀ cf, Front DD Θ St M (ac_N Ω) E cf → cf = fc0).
  Proof.
    intros Hwf Hwl Hc HE.
    destruct (chain_walk_tree i CF Hwl Hc) as (tr & Hv & Hct & _ & Htr).
    destruct cw_facts as (_ & HTr & _ & _ & _ & _ & _ & _ & _ & HAp & HA0 & HLsU).
    destruct Htr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hend0 & Hendp).
    set (fc0 := vi_out (vt_inst tr)) in *.
    assert (Hvwf : VWF DD (S'' i) ρ (CMk i CF) τ fc0) by (pose proof (VWF_of_tree _ _ Hv) as H; by rewrite Hct in H).
    assert (Hwo'' : WriteOnce (S'' i)) by (by eapply Valid_WO).
    exists fc0. split_and!; [done| |..].
    - intros fc Hfc. by eapply lem_vwf_fun_functional_VWF.
    - destruct (decide (length τs - num_factored τs τ = 0)) as [Hp0|Hp0].
      + destruct (HA0 Hp0) as (a & Ha & Ho & HaN).
        assert (E = MkLoc a ρ) as -> by (by injection (Observe_functional _ _ _ _ _ HE Ho)).
        destruct (Hend0 Hp0) as (am & dm & Ham & Hdm & _). rewrite Ha in Ham. injection Ham as <-.
        exists dm. by apply Front_pending.
      + destruct (HAp ltac:(lia)) as (a & Ha & Ho).
        assert (E = MkLoc a ρ) as -> by (by injection (Observe_functional _ _ _ _ _ HE Ho)).
        destruct (Hendp ltac:(lia)) as (a' & c0 & Ha' & Hc0 & Hv0). rewrite Ha in Ha'. injection Ha' as <-.
        exists fc0. eapply Front_traversal; [|done|exact HTr|exact Hv0].
        intros HN. by apply (Nursery_ClaimsWalk_disjoint _ _ _ _ _ (proj2 HM) Hnur Hwalk HN), (HLsU _ _ Ha).
    - intros Hp0. destruct (HA0 Hp0) as (a & Ha & Ho & HaN).
      assert (E = MkLoc a ρ) as -> by (by injection (Observe_functional _ _ _ _ _ HE Ho)).
      destruct (Hend0 Hp0) as (am & dm & Ham & Hdm & Hout). rewrite Ha in Ham. injection Ham as <-.
      exists dm. split_and!; [done|done|done|]. intros cf Hcf.
      eapply Front_functional; [done|apply HM|exact Hcf|by apply Front_pending].
    - intros Hp. destruct (HAp Hp) as (a & Ha & Ho).
      assert (E = MkLoc a ρ) as -> by (by injection (Observe_functional _ _ _ _ _ HE Ho)).
      destruct (Hendp Hp) as (a' & c0 & Ha' & Hc0 & Hv0). rewrite Ha in Ha'. injection Ha' as <-.
      assert (HN : MkLoc a ρ ∉ ac_N Ω).
      { intros HN. by apply (Nursery_ClaimsWalk_disjoint _ _ _ _ _ (proj2 HM) Hnur Hwalk HN), (HLsU _ _ Ha). }
      split; [done|]. intros cf Hcf.
      eapply Front_functional; [done|apply HM|exact Hcf|]. by eapply Front_traversal.
  Qed.

  (** The allocation entry at the destination exists: [A(R.π)] is a
      location, by the rule's own entry premise in either case. *)
  Lemma entry_front_entry : ∃ E, ObsAt DD Θ (ac_A Ω) ρ (OLoc E).
  Proof.
    destruct cw_facts as (_ & _ & _ & _ & _ & _ & _ & _ & _ & HAp & HA0 & _).
    destruct (decide (length τs - num_factored τs τ = 0)) as [Hp0|Hp0].
    - destruct (HA0 Hp0) as (a & _ & Ho & _). eauto.
    - destruct (HAp ltac:(lia)) as (a & _ & Ho). eauto.
  Qed.

  (** lem:entry-front-identity: a frontier witness of the allocation entry
      at the destination exists, and at every non-empty path [π'] of
      [typeAt(τ_R, π)] the result cursor and every frontier witness have
      the same projection, both defined. *)
  Theorem lem_entry_front_identity i CF E :
    WfDecl DD → WLog (AllocPos DD Θ M) St → MRes DD Θ M l (CMk i CF) →
    ObsAt DD Θ (ac_A Ω) ρ (OLoc E) →
    (∃ cf, Front DD Θ St M (ac_N Ω) E cf) ∧
    ∀ fc cf, VWF DD (S'' i) ρ (CMk i CF) τ fc → Front DD Θ St M (ac_N Ω) E cf →
      ∀ π', PathOf DD τ π' → π' ≠ [] → ∃ x, proj fc π' = Some x ∧ proj cf π' = Some x.
  Proof.
    intros Hwf Hwl Hc HE.
    destruct (entry_front_cases i CF E Hwf Hwl Hc HE) as (fc0 & Hv0 & Huniq & Hex & H0 & Hp).
    split; [done|]. intros fc cf Hfc Hcf π' Hπ' Hne.
    rewrite (Huniq fc Hfc). apply VWF_sorts in Hv0 as [_ Hsort].
    destruct (proj2 (proj_defined_iff _ _ _ Hsort) Hπ') as [x Hx].
    exists x. split; [done|].
    destruct (decide (length τs - num_factored τs τ = 0)) as [Hp0|Hp0].
    - destruct (H0 Hp0) as (dm & _ & _ & Hfc0 & Hfr). rewrite (Hfr cf Hcf).
      destruct π' as [|κ π]; [done|]. rewrite Hfc0, proj_tag_next_cons in Hx. done.
    - destruct (Hp ltac:(lia)) as [_ Hfr]. by rewrite (Hfr cf Hcf).
  Qed.

  (** The root, separately: where [p = 0] the result's root index is one
      past the frontier's and their entries agree; where [p > 0] the two
      cursors are equal. *)
  Theorem entry_front_root i CF E fc cf :
    WfDecl DD → WLog (AllocPos DD Θ M) St → MRes DD Θ M l (CMk i CF) →
    ObsAt DD Θ (ac_A Ω) ρ (OLoc E) →
    VWF DD (S'' i) ρ (CMk i CF) τ fc → Front DD Θ St M (ac_N Ω) E cf →
    (p = 0 → cur_idx fc = S (cur_idx cf) ∧ cur_sub fc = cur_sub cf) ∧ (0 < p → fc = cf).
  Proof.
    intros Hwf Hwl Hc HE Hfc Hcf.
    destruct (entry_front_cases i CF E Hwf Hwl Hc HE) as (fc0 & Hv0 & Huniq & _ & H0 & Hp).
    rewrite (Huniq fc Hfc). split.
    - intros Hp0. destruct (H0 Hp0) as (dm & _ & _ & -> & Hfr). by rewrite (Hfr cf Hcf).
    - intros Hp'. destruct (Hp Hp') as [_ Hfr]. by rewrite (Hfr cf Hcf).
  Qed.
End chain_walk.
