(** * lem:preservation-dc: the store clauses read directly at the post-state

    The -dc proof's paragraph "Output store well-formedness, clause by
    clause", at its clauses swf:complete, swf:constraints, swf:nursery,
    swf:nursery-cross, swf:chains, swf:straddler and swf:entry-max: the
    Rocq counterpart of Lean's [dc_complete], [CReal.extend],
    [dc_nursery], [dc_nurseryCross], [dc_chains], [dc_straddler] and
    [dc_entryMax] ([Results/DCStoreWF1.lean]).

    The post-state is exact: the store [S⁺ = snoc S (ρ[i], K)] at the
    destination's own resolution [⟨i⟩CF]; [M], [Θ] and [C] unchanged;
    [Σ ∪ {l}]; and [A_o], [N_o], [U_o] the rule's own outputs, read only
    through the where-clause ([Results/DCWhere.v]).

    Cores (each states the restoration and readiness facts it reads;
    swf:chains, swf:straddler and swf:entry-max read only the store-free
    [DCFamObs]):
    - [dc_complete_core]: retained members' traversals transported
      ([cov_VWF_extend]); the destination's the constructor's over [S⁺].
    - [Realizes_extend], [CReal_extend]: realization transport across an
      extension of a write-once store; the [after] and [advanceField]
      branches' traversals are transported, the others read [M] alone.
    - [dc_nursery_core]: [lem_writeonce_datacon_core] read as the
      clause ([written_at_spec]).
    - [NurseryCross_sub], [ChainsRoots_sub], [ChainsUses_sub]: the clauses
      quantify over members only, and [N_o ⊆ N].
    - [dc_chains_core]: conjuncts 1 and 2 from [N_o ⊆ N] (both directions
      of conjunct 1 are input instances); conjunct 3 in the family vacuous
      ([L^{ρ.π'} ∉ N_o]), outside it the input's.
    - [dc_straddler_core]: in the family vacuous — a spanning member would
      stand in [N_o] at [ρ.(π' ++ π'')], [π' ++ π''] a non-empty path of
      [τ]; outside it, [Spans_{N_o} ⇒ Spans_N] and the input's chain root.
    - [dc_entrymax_core]: at [ρ] the entry is [l] and [DCReady]
      (lem:ready-nursery's conclusion) bounds every member of [N_o] there;
      deeper in the family vacuous; outside it the input's.

    [SWFEleven] collects eleven of def:storewf's fourteen clauses: all but
    swf:node-order, swf:cursor-cut and swf:member-front. It is not
    StoreWF ([StoreWF_iff_eleven] states what is missing).

    [dc_post_eleven] is the rooted application: from lem:preservation-lv's
    hypotheses at a [D_step] deriving [K(l, v⃗)] ([Γ] arbitrary, [Q]
    possibly nonempty, no [CfgWF], no post-state invariant supplied) and
    the actual D-DataConstructor [BasicStep]: the step's resolution, store
    and traversal ([dc_root_facts]); the where-clause agreement at
    [D_step]'s own rule; no key of [Q] in [A_o] ([dcr_occurrence]);
    [DCFamFacts] at [D_step]'s own outputs ([dc_root_facts]'s (R1)); and
    [SWFEleven] at [Σ ∪ {l}, C, A_o, N_o, U_o, M, S⁺] — the seven clauses
    here, AllocWF ([dc_allocwf_core]) and lem:cover-datacon's three
    consumable clauses ([lem_cover_datacon]). Readiness is derived
    ([lem_ready_nursery_root] at [D_step]); nothing is asked of the
    caller beyond [PresHyps] and the step. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Store Results.Store Syntax Envs Results.Envs Resolve
  Results.Resolve Traversal Results.Traversal Decide Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent
  Admission Results.Admission Dynamic Results.Dynamic Results.Adequacy Chains StoreWF Results.StoreWF Alloc Results.Alloc
  Results.Inversion Results.ChainWalk Results.DCStep Results.CoverDatacon Results.WriteOnceDatacon Results.ReadyNursery
  Results.PreservationLV Results.DCRoot Results.DCWhere Results.DCAlloc.

(** ** Clauses that transport or shrink *)

Section transport.
  Context {DD : Decls} {Θ : Theta}.

  (** swf:complete: retained members keep their traversals, the new member
      [l] carries the one given over the extended store. *)
  Lemma dc_complete_core S S' M Σ l c τ f :
    Complete DD Θ S M Σ → Extends S S' → WriteOnce S' → MRes DD Θ M l c → TyAt DD Θ (loc_pos l) τ →
    VWF DD S' (loc_pos l) c τ f → Complete DD Θ S' M (Σ ∪ {[l]}).
  Proof.
    intros Hc He Hw Hl Hτ Hf x [Hx|Hx%elem_of_singleton]%elem_of_union; [|subst x].
    - destruct (Hc x Hx) as (c0 & Hc0 & τ0 & c' & Hτ0 & Hv). exists c0. split; [done|].
      exists τ0, c'. split; [done|]. by eapply cov_VWF_extend.
    - exists c. split; [done|]. by exists τ, f.
  Qed.

  (** swf:constraints: the [start] and [advanceTags] branches read [M]
      alone; the [after] and [advanceField] branches' traversals are
      transported; the replacement equation reads [M]. *)
  Lemma Realizes_extend S S' M x le :
    Extends S S' → WriteOnce S' → Realizes DD Θ S M x le → Realizes DD Θ S' M x le.
  Proof.
    intros He Hw Hx. destruct Hx.
    - by eapply Real_Start.
    - by eapply Real_Tags.
    - eapply Real_After; [done|done|done|]. by eapply cov_VWF_extend.
    - eapply Real_Field; [done|done|done|done| |done]. by eapply cov_VWF_extend.
  Qed.

  Lemma CReal_extend S S' C M : Extends S S' → WriteOnce S' → CReal DD Θ S C M → CReal DD Θ S' C M.
  Proof. intros He Hw H x le Hx. by eapply Realizes_extend, H. Qed.

  (** swf:nursery-cross and swf:chains' first two conjuncts quantify over
      members only: a smaller pending set inherits them. *)
  Lemma NurseryCross_sub M N N' : (∀ x, x ∈ N' → x ∈ N) → NurseryCross DD Θ M N → NurseryCross DD Θ M N'.
  Proof. intros Hs H x y cx cy τ π1 π3 kx1 ky1 kx2 ky2 Hx Hy. apply H; by apply Hs. Qed.

  Lemma ChainsRoots_sub C M N N' : (∀ x, x ∈ N' → x ∈ N) → ChainsRoots DD Θ C M N → ChainsRoots DD Θ C M N'.
  Proof. intros Hs H x y cx cy Hx Hy. apply H; by apply Hs. Qed.

  Lemma ChainsUses_sub C N N' : (∀ x, x ∈ N' → x ∈ N) → ChainsUses C N → ChainsUses C N'.
  Proof. intros Hs H x l1 l2 le1 le2 Hx. apply H. by apply Hs. Qed.
End transport.

(** lem:ready-nursery's conclusion, read as a premise: every member of
    [N_o] standing at [l]'s position has root index at most [M(l)]'s. *)
Definition DCReady (DD : Decls) (Θ : Theta) (M : MEnv) (N' : LocSet) (l : Loc) : Prop :=
  ∀ x c cx, x ∈ N' → loc_pos x = loc_pos l → MRes DD Θ M l c → MRes DD Θ M x cx → cur_idx cx ≤ cur_idx c.

(** ** The clauses read at the rule *)

Section dcs.
  Context {DD : Decls}.
  Context {τs : list Ty} {Ls Ls' : list Atom} {Θ : Theta} {Γ : TEnv} {Σ : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} {K : Con} {l : Loc} {vs : list Val} {t : LTy} {A' : AEnv} {N' U' : LocSet}.
  Context (Hr : Rule_Data DD τs Ls Ls'
    (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K l vs) t (MkAlCtx A' N' U'))).

  Local Notation ρ := (loc_pos l).
  Local Notation L := (loc_atom l).
  Local Notation τ := (lty_ty t).

  (** swf:nursery: lem:writeonce-datacon's surviving-pending unwrittenness
      at [S⁺]. *)
  Lemma dc_nursery_core S M i CF :
    Nursery DD Θ S M N → Chains DD Θ C A M N → MRes DD Θ M l (CMk i CF) →
    Nursery DD Θ (snoc S (MkAddr ρ i) K) M N'.
  Proof.
    intros Hn (Hroots & Huses & Hentry) Hc x Hx.
    destruct (lem_writeonce_datacon_core (Θ := Θ) τs Ls Ls' Γ Σ C A N U K l vs t A' N' U' S M i CF
      Hn Hroots Huses Hentry Hr Hc x Hx) as (c & Hcx & Hna).
    exists c. split; [done|]. by rewrite written_at_spec.
  Qed.

  Context (HF : DCFamObs DD Θ l τ A' N').

  Lemma dc_chains_core M : Chains DD Θ C A M N → Chains DD Θ C A' M N'.
  Proof.
    intros (Hroots & Huses & Hentry). split_and!.
    - exact (ChainsRoots_sub C M N N' (dcw_N_sub Hr) Hroots).
    - exact (ChainsUses_sub C N N' (dcw_N_sub Hr) Huses).
    - intros R π E Ho HE. destruct (decide (DCFam ρ (MkPos R π))) as [Hin|Hout].
      + (* in the family the entry is [L^{ρ.π'}], outside [N_o] *)
        destruct (dca_entry_obs Hr R π E HF Hin Ho) as (_ & _ & _ & _ & _ & HnN & _). done.
      + apply (Hentry R π E); [by apply (dcw_obs_out Hr)|by apply (dcw_N_sub Hr)].
  Qed.

  Lemma dc_straddler_core : Straddler DD Θ C A N → Straddler DD Θ C A' N'.
  Proof.
    intros Hst R π E x Ho Hx Hpos Hsp. destruct (decide (DCFam ρ (MkPos R π))) as [Hin|Hout].
    - (* in the family: no member of [N_o] stands strictly below [ρ] *)
      exfalso. destruct (dca_entry_obs Hr R π E HF Hin Ho) as (π' & Heq & Hp & Hall & _).
      destruct Hsp as (π'' & τ'' & Hne & Hty'' & Hp'' & Hmem).
      assert (Hpp : PathOf DD τ (π' ++ π'')) by (eapply PathOf_app; [apply Hall, Hty''|done]).
      destruct (HF (π' ++ π'') Hpp) as (_ & _ & H3).
      refine (H3 _ _ Hmem _).
      + intros Hn. apply Hne. by apply app_eq_nil in Hn as [_ ->].
      + simpl. unfold Below. by rewrite Heq, pos_extend_app.
    - apply (Hst R π E x); [by apply (dcw_obs_out Hr)|by apply (dcw_N_sub Hr)|done|].
      destruct Hsp as (π'' & τ'' & Hne & Hty'' & Hp'' & Hmem).
      exists π'', τ''. split_and!; [done|done|done|]. by apply (dcw_N_sub Hr).
  Qed.

  Lemma dc_entrymax_core M : EntryMax DD Θ A M N → DCReady DD Θ M N' l → EntryMax DD Θ A' M N'.
  Proof.
    intros Hem Hrd R π E x cx cE Ho Hx Hpos Hcx HcE. destruct (decide (DCFam ρ (MkPos R π))) as [Hin|Hout].
    - destruct (dca_entry_obs Hr R π E HF Hin Ho) as (π' & Heq & _ & _ & -> & _ & H3).
      destruct (decide (π' = [])) as [->|Hne].
      + (* at [ρ]: the entry is [l]; readiness *)
        rewrite pos_extend_nil in Heq. rewrite Heq, cw_loc_eta in HcE. rewrite Heq in Hpos.
        by apply (Hrd x cE cx).
      + (* strictly below [ρ]: no member of [N_o] stands there *)
        exfalso. by apply (H3 Hne x Hx).
    - apply (Hem R π E x cx cE); [by apply (dcw_obs_out Hr)|by apply (dcw_N_sub Hr)|done|done|done].
  Qed.
End dcs.

(** ** Eleven of the fourteen clauses *)

(** def:storewf's clauses other than swf:node-order, swf:cursor-cut and
    swf:member-front, in [StoreWF]'s order. Not StoreWF. *)
Definition SWFEleven (DD : Decls) (Θ : Theta) (Σ : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (M : MEnv)
    (S : Store) : Prop :=
  Complete DD Θ S M Σ ∧ CReal DD Θ S C M ∧ AllocWF DD Θ S M A N ∧ Nursery DD Θ S M N ∧
  ClaimsWalk DD Θ S M U ∧ ClaimsCover DD Θ S M U ∧ ClaimsDisjoint DD Θ S M U ∧
  Chains DD Θ C A M N ∧ EntryMax DD Θ A M N ∧ Straddler DD Θ C A N ∧ NurseryCross DD Θ M N.

Lemma StoreWF_iff_eleven DD Θ Σ C A N U M S :
  StoreWF DD Θ Σ C A N U M S ↔
  SWFEleven DD Θ Σ C A N U M S ∧ NodeOrder DD Θ S M U ∧ CursorCut DD Θ S M N U ∧ MemberFront DD Θ S A M N U.
Proof. unfold StoreWF, SWFEleven. naive_solver. Qed.

(** ** The rooted application *)

Section dcs_rooted.
  Context {DD : Decls} {FD : list FunDecl} {b : Boot} {Θ : Theta} {St : Store} {M : MEnv} {Eout : Ctx}.
  Context {Dstep Droot D0 : rtree TLabel} {Q : gset Region} {p : NodeAddr}.
  Context {G : TyCtx} {Ω : AlCtx} {K : Con} {l : Loc} {vs : list Val} {τ̂ : LTy} {Ωo : AlCtx} {Ntgt Utgt : LocSet}.
  Context (H : PresHyps DD FD b Θ St M Eout Dstep Droot D0 Q p G Ω (EData K l vs) τ̂ Ωo Ntgt Utgt).

  Local Notation ρ := (loc_pos l).

  Theorem dc_post_eleven Θ' S' M' r' :
    BasicStep DD FD Θ St M Eout (EData K l vs) Θ' S' M' r' →
    ∃ i CF f,
      (* the actual step *)
      MRes DD Θ M l (CMk i CF) ∧ (∀ c, MRes DD Θ M l c → c = CMk i CF) ∧
      Θ' = Θ ∧ M' = M ∧ r' = EVal (VLoc l) ∧ S' = snoc St (MkAddr ρ i) K ∧
      VWF DD S' ρ (CMk i CF) (lty_ty τ̂) f ∧
      (* the where-clause at D_step's own rule *)
      (∀ x, x ∈ ac_N Ωo → x ∈ ac_N Ω) ∧
      (∀ x, ¬ DCFam ρ (loc_pos x) → (x ∈ ac_N Ωo ↔ x ∈ ac_N Ω) ∧ (x ∈ ac_U Ωo ↔ x ∈ ac_U Ω)) ∧
      (∀ R π o, ¬ DCFam ρ (MkPos R π) → Observe DD Θ (ac_A Ωo) R π o ↔ Observe DD Θ (ac_A Ω) R π o) ∧
      (* no inert key reappears *)
      (∀ R, R ∈ Q → ac_A Ωo !! R = None) ∧
      (* restoration at D_step's own outputs, and the eleven clauses *)
      DCFamFacts DD Θ S' M l (lty_ty τ̂) (ac_A Ωo) (ac_N Ωo) ∧
      SWFEleven DD Θ (tc_S G ∪ {[l]}) (tc_C G) (ac_A Ωo) (ac_N Ωo) (ac_U Ωo) M S'.
  Proof.
    intros Hst.
    pose proof (ph_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hv.
    pose proof (ph_concl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hct.
    pose proof (ph_msort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as HM.
    destruct (ph_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (Hlog & Hwf & Hswf & _).
    destruct (dcr_occurrence H) as (Ωr & er & τr & Ωr' & Ω0 & Ω0' & τs0 & Ls0 & Ls0' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
      _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HQ & _).
    destruct (dc_root_facts H _ _ _ _ Hst)
      as (i & CF & f & Hc & Hu & -> & -> & -> & -> & Hfr & Hwl & _ & Hty & Hf & _ & HR1 & _).
    destruct (lem_cover_datacon Dstep Θ G Ω K l vs τ̂ Ωo St M Hv Hct Hwf HM Hlog Hswf)
      as (i' & CF' & Hc' & _ & _ & Hwalk' & Hcov' & _ & Hdis').
    pose proof (Hu _ Hc') as [= -> ->].
    assert (Hrd : DCReady DD Θ M (ac_N Ωo) l).
    { intros x c cx Hx Hpos Hlc Hxc.
      destruct Hswf as (_ & Hcr & _ & Hnur & Hwalk & _ & _ & _ & Hemax & _).
      exact (lem_ready_nursery_root Dstep Θ G Ω K l vs τ̂ Ωo St M x Hv Hct Hwf HM Hlog Hcr Hnur Hwalk Hemax Hpos Hx
        c cx Hlc Hxc). }
    destruct (tinv_data Dstep Θ G Ω K l vs τ̂ Ωo Hv Hct) as (τs & Ls & Ls' & ks & _ & Hr & _).
    pose proof (DCRestores_famfacts _ _ _ _ _ _ _ _ _ _ _ _ _ HR1) as HF.
    assert (Hwo : WriteOnce (snoc St (MkAddr ρ i) K)) by apply Hwl.
    assert (Hext : Extends St (snoc St (MkAddr ρ i) K)) by by apply Extends_snoc.
    exists i, CF, f. split_and!; [done|done|done|done|done|done|done| | | | |done| ].
    - destruct G as [Γ Σ C], Ω as [A N U], Ωo as [A' N' U']. cbn [tc_S tc_C ac_A ac_N ac_U] in *. exact (dcw_N_sub Hr).
    - destruct G as [Γ Σ C], Ω as [A N U], Ωo as [A' N' U']. cbn [tc_S tc_C ac_A ac_N ac_U] in *.
      intros x Hx. split; [exact (dcw_N_out Hr x Hx)|exact (dcw_U_out Hr x Hx)].
    - destruct G as [Γ Σ C], Ω as [A N U], Ωo as [A' N' U']. cbn [tc_S tc_C ac_A ac_N ac_U] in *.
      exact (dcw_obs_out Hr).
    - intros R HR. by destruct (HQ R HR) as (_ & _ & _ & ? & _).
    - destruct G as [Γ Σ C], Ω as [A N U], Ωo as [A' N' U']. cbn [tc_S tc_C ac_A ac_N ac_U] in *.
      destruct Hswf as (Hcomp & Hcr & Halloc & Hnur & _ & _ & _ & Hch & Hemax & _ & _ & Hstr & _ & Hnc).
      split_and!.
      + by eapply dc_complete_core.
      + by eapply CReal_extend.
      + by apply (dc_allocwf_core Hr).
      + by eapply (dc_nursery_core Hr).
      + done.
      + done.
      + done.
      + by apply (dc_chains_core Hr (DCFamFacts_obs HF) M).
      + by apply (dc_entrymax_core Hr (DCFamFacts_obs HF) M).
      + by apply (dc_straddler_core Hr (DCFamFacts_obs HF)).
      + exact (NurseryCross_sub M N N' (dcw_N_sub Hr) Hnc).
  Qed.
End dcs_rooted.
