(** * lem:preservation-dc: output allocation well-formedness

    The -dc proof's paragraph "Output allocation well-formedness":
    clause swf:allocation at [S⁺; M; A_o; N_o], the Rocq counterpart of
    Lean's [dc_allocWF] ([Results/DCAlloc.lean]) and of [DCFam.at]
    ([Results/DCStoreWF1.lean]).

    - [DCFamFacts]: the restoration facts the cores read, at every path
      [π'] of [τ] (items 1–3 of lem:constructor-restores, at the output
      components and the store given): a type [τ'] at [π'];
      [A_o(ρ.π') = L^{ρ.π'}]; [L^{ρ.π'} ∉ N_o]; [M(L^{ρ.π'}) = iπ]; a
      traversal over the store from [iπ] at [τ'] or [iπ]'s root cell
      unwritten (awf:entry-written's disjunction, as a proposition about
      [M] and the store, not as an assertion of the item); and, at
      [π' ≠ ε], no member of [N_o] standing at [ρ.π'].
      [DCRestores_famfacts]: (R1) [DCRestores] implies it at [S⁺].
    - [DCFamObs]: its store-free part (observation, absence from [N_o],
      nothing of [N_o] below [ρ]), all swf:chains, swf:straddler and
      swf:entry-max read; [DCFamFacts_obs], [dca_entry_obs].
    - [dca_entry]: at a position of the positional family with an
      observation [E], the suffix [π'] is first shown a path of [τ]
      ([dcw_fam_obs]); then restoration names [E = L^{ρ.π'}], its
      resolution and the disjunction.
    - [dc_allocwf_core]: from the rule ([Rule_Data]), input
      allocation well-formedness, [S⁺] write-once and [DCFamFacts]:
      [AllocWF S⁺ M A_o N_o]. awf:unstarted is read at the input (the
      destination's region is started in both; elsewhere [A_o(R) = φ]
      exactly where [A(R) = φ]). awf:entry inside the family is
      restoration's; outside it the input's, with [N_o]/[N] agreement
      there, transport of a traversal across the append
      ([cov_VWF_extend]), an unwritten cell at a position other than
      [ρ] staying unwritten ([dc_append_written_other]) and
      [MaxIdx] unchanged there ([max_idx_snoc_other]). Output allocation
      well-formedness is not assumed anywhere.
    - [dc_allocwf]: the rooted application. From lem:preservation-lv's
      hypotheses at a [D_step] deriving [K(l, v⃗)] ([Γ] arbitrary, [Q]
      possibly nonempty, no [CfgWF]) and the actual D-DataConstructor
      [BasicStep]: the rule is [D_step]'s own ([tinv_data]), the input
      allocation well-formedness [D_step]'s input's ([ph_swf]), and
      [DCFamFacts] from [dc_root_facts]'s (R1) at [D_step]'s own outputs. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Store Results.Store Syntax Envs Results.Envs Resolve
  Results.Resolve Traversal Results.Traversal Decide Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent
  Admission Results.Admission Dynamic Results.Dynamic Results.Adequacy StoreWF Results.StoreWF Alloc Results.Alloc
  Results.Inversion Results.ChainWalk Results.DCStep Results.CoverDatacon Results.PreservationLV Results.DCRoot
  Results.DCWhere.

(** ** The restoration facts read in the family *)

Definition DCFamFacts (DD : Decls) (Θ : Theta) (S' : Store) (M : MEnv) (l : Loc) (τ : Ty) (A' : AEnv) (N' : LocSet)
    : Prop :=
  ∀ π', PathOf DD τ π' → ∃ iπ τ', TypeAt DD τ π' τ' ∧
    ObsAt DD Θ A' (pos_extend (loc_pos l) π') (OLoc (MkLoc (loc_atom l) (pos_extend (loc_pos l) π'))) ∧
    MkLoc (loc_atom l) (pos_extend (loc_pos l) π') ∉ N' ∧
    MRes DD Θ M (MkLoc (loc_atom l) (pos_extend (loc_pos l) π')) iπ ∧
    EntryWritten DD S' (pos_extend (loc_pos l) π') iπ τ' ∧
    (π' ≠ [] → ∀ x, x ∈ N' → loc_pos x ≠ pos_extend (loc_pos l) π').

Lemma DCRestores_famfacts DD Θ St M l K τ i CF f A' N' U' :
  DCRestores DD Θ St M l K τ i CF f A' N' U' →
  DCFamFacts DD Θ (snoc St (MkAddr (loc_pos l) i) K) M l τ A' N'.
Proof.
  intros HR π' Hp. destruct (HR π' Hp) as (iπ & τ' & _ & Hta & _ & Hobs & HnN & Hres & Hw & _ & _ & H3 & _).
  exists iπ, τ'. split_and!; done.
Qed.

(** The store-free part, all that swf:chains, swf:straddler and
    swf:entry-max read: the output observation, absence from [N_o], and
    no member of [N_o] strictly below [ρ]. *)
Definition DCFamObs (DD : Decls) (Θ : Theta) (l : Loc) (τ : Ty) (A' : AEnv) (N' : LocSet) : Prop :=
  ∀ π', PathOf DD τ π' →
    ObsAt DD Θ A' (pos_extend (loc_pos l) π') (OLoc (MkLoc (loc_atom l) (pos_extend (loc_pos l) π'))) ∧
    MkLoc (loc_atom l) (pos_extend (loc_pos l) π') ∉ N' ∧
    (π' ≠ [] → ∀ x, x ∈ N' → loc_pos x ≠ pos_extend (loc_pos l) π').

Lemma DCFamFacts_obs {DD Θ S' M l τ A' N'} : DCFamFacts DD Θ S' M l τ A' N' → DCFamObs DD Θ l τ A' N'.
Proof. intros HF π' Hp. destruct (HF π' Hp) as (_ & _ & _ & ? & ? & _ & _ & ?). done. Qed.

Section dca.
  Context {DD : Decls}.
  Context {τs : list Ty} {Ls Ls' : list Atom} {Θ : Theta} {Γ : TEnv} {Σ : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} {K : Con} {l : Loc} {vs : list Val} {t : LTy} {A' : AEnv} {N' U' : LocSet}.
  Context (Hr : Rule_Data DD τs Ls Ls'
    (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K l vs) t (MkAlCtx A' N' U'))).

  Local Notation ρ := (loc_pos l).
  Local Notation L := (loc_atom l).
  Local Notation τ := (lty_ty t).

  (** At a family position with an observation [E]: the suffix is a path
      of [τ] (derived first), and restoration there names [E], its
      resolution and the disjunction; below [ρ], [N_o] has no member at
      the position. *)
  Lemma dca_entry S' M R π E :
    DCFamFacts DD Θ S' M l τ A' N' → DCFam ρ (MkPos R π) → Observe DD Θ A' R π (OLoc E) →
    ∃ π' iπ τ', MkPos R π = pos_extend ρ π' ∧ PathOf DD τ π' ∧ TypeAt DD τ π' τ' ∧
      TyAt DD Θ (MkPos R π) τ' ∧ (∀ τ0, TyAt DD Θ (MkPos R π) τ0 → TypeAt DD τ π' τ0) ∧
      E = MkLoc L (MkPos R π) ∧ E ∉ N' ∧ MRes DD Θ M E iπ ∧ EntryWritten DD S' (MkPos R π) iπ τ' ∧
      (π' ≠ [] → ∀ x, x ∈ N' → loc_pos x ≠ MkPos R π).
  Proof.
    intros HF Hin Ho. destruct (dcw_fam_obs Hr A' R π _ Hin Ho) as (π' & Heq & Hp & Hall).
    assert (R = pos_region ρ ∧ π = pos_path ρ ++ π') as [-> ->] by (unfold pos_extend in Heq; by injection Heq).
    destruct (HF π' Hp) as (iπ & τ' & Hta & Hobs & HnN & Hres & Hw & H3).
    pose proof (Observe_functional _ _ _ _ _ Ho Hobs) as [= ->].
    exists π', iπ, τ'. split_and!; try done.
    destruct (dcw_tyat Hr) as (τR & HΘ & Hτ). exists τR. split; [done|]. simpl. by eapply TypeAt_app.
  Qed.

  (** The same reading from the store-free facts only. *)
  Lemma dca_entry_obs R π E :
    DCFamObs DD Θ l τ A' N' → DCFam ρ (MkPos R π) → Observe DD Θ A' R π (OLoc E) →
    ∃ π', MkPos R π = pos_extend ρ π' ∧ PathOf DD τ π' ∧ (∀ τ0, TyAt DD Θ (MkPos R π) τ0 → TypeAt DD τ π' τ0) ∧
      E = MkLoc L (MkPos R π) ∧ E ∉ N' ∧ (π' ≠ [] → ∀ x, x ∈ N' → loc_pos x ≠ MkPos R π).
  Proof.
    intros HF Hin Ho. destruct (dcw_fam_obs Hr A' R π _ Hin Ho) as (π' & Heq & Hp & Hall).
    assert (R = pos_region ρ ∧ π = pos_path ρ ++ π') as [-> ->] by (unfold pos_extend in Heq; by injection Heq).
    destruct (HF π' Hp) as (Hobs & HnN & H3).
    pose proof (Observe_functional _ _ _ _ _ Ho Hobs) as [= ->].
    exists π'. split_and!; done.
  Qed.

  (** ** Output allocation well-formedness, from explicit restoration facts *)

  Theorem dc_allocwf_core S M i :
    AllocWF DD Θ S M A N → WriteOnce (snoc S (MkAddr ρ i) K) →
    DCFamFacts DD Θ (snoc S (MkAddr ρ i) K) M l τ A' N' →
    AllocWF DD Θ (snoc S (MkAddr ρ i) K) M A' N'.
  Proof.
    intros [Hun Hent] Hwo HF.
    assert (Hext : Extends S (snoc S (MkAddr ρ i) K)).
    { apply Extends_snoc. by apply WriteOnce_snoc in Hwo as [_ ?]. }
    split.
    - (* awf:unstarted: the destination's region is started in both; elsewhere the input's *)
      intros R HU. apply (dcw_unstarted Hr) in HU. by apply Hun.
    - intros R π E Ho. destruct (decide (DCFam ρ (MkPos R π))) as [Hin|Hout].
      + (* in the family: restoration *)
        destruct (dca_entry _ _ R π E HF Hin Ho) as (π' & iπ & τ' & _ & _ & _ & Hty & _ & -> & HnN & Hres & Hw & _).
        exists iπ, τ'. split_and!; [done|done|by intros _|by intros ?].
      + (* outside it: the input's *)
        apply (dcw_obs_out Hr) in Ho; [|done].
        destruct (Hent R π E Ho) as (c & τ0 & Hres & Hty & Hw & Hp).
        assert (HE : loc_pos E = MkPos R π).
        { apply Observe_loc_iff in Ho as (? & ? & ? & _ & _ & _ & _ & ->). done. }
        assert (HEN : E ∈ N' ↔ E ∈ N). { apply (dcw_N_out Hr). by rewrite HE. }
        assert (Hne : MkPos R π ≠ ρ). { intros Hq. apply Hout. rewrite Hq. apply DCFam_self. }
        exists c, τ0. split_and!; [done|done| |].
        * intros HEn. destruct (Hw (λ H, HEn (proj2 HEN H))) as [[c' Hv]|Hu].
          -- left. exists c'. by eapply cov_VWF_extend.
          -- right. by rewrite dc_append_written_other.
        * intros HEn. unfold EntryPending. rewrite max_idx_snoc_other; [by apply Hp, HEN|].
          simpl. intros Hq. by apply Hne.
  Qed.
End dca.

(** ** The rooted application *)

Section dca_rooted.
  Context {DD : Decls} {FD : list FunDecl} {b : Boot} {Θ : Theta} {St : Store} {M : MEnv} {Eout : Ctx}.
  Context {Dstep Droot D0 : rtree TLabel} {Q : gset Region} {p : NodeAddr}.
  Context {G : TyCtx} {Ω : AlCtx} {K : Con} {l : Loc} {vs : list Val} {τ̂ : LTy} {Ωo : AlCtx} {Ntgt Utgt : LocSet}.
  Context (H : PresHyps DD FD b Θ St M Eout Dstep Droot D0 Q p G Ω (EData K l vs) τ̂ Ωo Ntgt Utgt).

  (** At the actual step: [AllocWF S' M A_o N_o] at [D_step]'s own
      outputs, with [S'] the step's own store. *)
  Theorem dc_allocwf Θ' S' M' r' :
    BasicStep DD FD Θ St M Eout (EData K l vs) Θ' S' M' r' →
    ∃ i CF, MRes DD Θ M l (CMk i CF) ∧ Θ' = Θ ∧ M' = M ∧ S' = snoc St (MkAddr (loc_pos l) i) K ∧
      AllocWF DD Θ S' M (ac_A Ωo) (ac_N Ωo).
  Proof.
    intros Hst.
    destruct (dc_root_facts H _ _ _ _ Hst)
      as (i & CF & f & Hc & _ & -> & -> & _ & -> & _ & Hwl & _ & _ & _ & _ & HR1 & _).
    destruct (tinv_data Dstep Θ G Ω K l vs τ̂ Ωo (ph_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)
      (ph_concl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as (τs & Ls & Ls' & ks & _ & Hr & _).
    pose proof (ph_swf H) as Hswf.
    exists i, CF. split_and!; [done|done|done|done|].
    destruct G as [Γ Σ C], Ω as [A N U], Ωo as [A' N' U']. cbn [tc_S tc_C ac_A ac_N ac_U] in *.
    apply (dc_allocwf_core Hr); [apply Hswf|apply Hwl|by apply DCRestores_famfacts in HR1].
  Qed.
End dca_rooted.
