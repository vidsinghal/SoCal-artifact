(** * lem:initial-cfgwf

    [lem_initial_cfgwf_at]: at an admission witness [AdmittedWith P b Θ t τ̂ Ω'],
    the configuration [⟨Θ_{P;b}; ε; M_0; e_0⟩] is well formed at [τ̂]'s type,
    its witness being the tree's own main premise [k] (the child
    [ks !! |fd⃗|] of [t]), with its own inputs [∅; ∅; C_0; A_0; N_0; ∅], its
    outputs, and [τ̂]'s location as the result location.
    [lem_initial_cfgwf] is the admission-level form, and [initial_wlog] the
    write-log consequence the lemma states.

    Each store clause is proved, at the initial components:
    - [Complete], [ClaimsCover], [ClaimsDisjoint], [NodeOrder] and
      [CursorCut] by their own empty quantifiers: [Σ = ∅], [U = ∅], and no
      written index of [ε] (the allocated positions of [M_0] are not
      empty);
    - realization, allocation and nursery at every bootstrap path;
    - [Chains] by the singleton-chain argument (two pending members at one
      position are one), no source of [C_0], and so no use;
    - [EntryMax] and [MemberFront] by actual inequalities (equal indices,
      at every boundary and frontier: each is the member's resolution);
    - [Straddler] by the chain-root argument ([E] is its own root);
    - [NurseryCross] because its strict antecedent cannot hold.

    No store clause, frontier oracle or configuration invariant is assumed:
    everything is read off the witness. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs Resolve Results.Resolve StoreView Traversal
  Results.Traversal Deriv Chains Typing Results.Typing Admission Results.Admission Coherent Results.Coherent
  Results.Adequacy Results.InitPrereq Alloc Results.Alloc Results.AllocInit StoreWF Results.StoreWF.

Section init.
  Context (P : Top) (b : Boot) (Θ : Theta) (t : rtree TLabel) (τ̂ : LTy) (Ω' : AlCtx).
  Context (Ha : AdmittedWith P b Θ t τ̂ Ω').

  Local Notation DD := (top_decls P).
  Local Notation FD := (top_funs P).
  Local Notation C0 := ({[loc_root (b_atom b) (b_reg b) := LStart (b_reg b) (b_ty b)]} : CEnv).
  Local Notation G0 := (MkTyCtx ∅ ∅ {[loc_root (b_atom b) (b_reg b) := LStart (b_reg b) (b_ty b)]}).
  Local Notation M0 := (init_menv (top_decls P) b).
  Local Notation z := (zero_cursor (top_decls P) (b_ty b)).

  Lemma icfg_boot : Θ !! b_reg b = Some (b_ty b).
  Proof. apply (init_theta_boot _ _ _ _ _ _ Ha). Qed.

  (** An observation at [A_0] is the bootstrap entry at a bootstrap path. *)
  Lemma icfg_obs A0 R π E :
    StartedOnly DD Θ (b_reg b) (b_atom b) A0 → Observe DD Θ A0 R π (OLoc E) →
    R = b_reg b ∧ E = MkLoc (b_atom b) (MkPos (b_reg b) π) ∧ PathOf DD (b_ty b) π.
  Proof.
    intros (τR & HL & HA) Ho. rewrite icfg_boot in HL. injection HL as <-.
    apply (Observe_proper _ _ _ _ _ HA) in Ho as (τR & HL & Hp & [(HR & _)|(f & L & HR & Hf & HE)]).
    - apply lookup_singleton_Some in HR as [_ [=]].
    - apply lookup_singleton_Some in HR as [<- [= <-]]. apply fam_const_Some in Hf as [-> _].
      injection HE as ->. rewrite icfg_boot in HL. injection HL as <-. done.
  Qed.

  Lemma icfg_seed N0 x : SeedSet DD Θ (b_reg b) (b_atom b) N0 → x ∈ N0 →
    ∃ π, PathOf DD (b_ty b) π ∧ x = MkLoc (b_atom b) (MkPos (b_reg b) π).
  Proof.
    intros HN Hx. apply HN in Hx as (π & (τR & HL & Hp) & ->). rewrite icfg_boot in HL. injection HL as <-.
    by exists π.
  Qed.

  (** Two pending members at one position are one. *)
  Lemma icfg_seed_same_pos N0 x y :
    SeedSet DD Θ (b_reg b) (b_atom b) N0 → x ∈ N0 → y ∈ N0 → loc_pos x = loc_pos y → x = y.
  Proof.
    intros HN Hx Hy Hp. destruct (icfg_seed _ _ HN Hx) as (π & _ & ->). destruct (icfg_seed _ _ HN Hy) as (π' & _ & ->).
    simpl in Hp. by injection Hp as ->.
  Qed.

  Lemma icfg_M0_unique l c1 c2 : MRes DD Θ M0 l c1 → MRes DD Θ M0 l c2 → c1 = c2.
  Proof. apply MRes_functional, init_atoms. Qed.

  (** All fourteen store clauses at the initial components. *)
  Theorem init_storewf A0 N0 :
    StartedOnly DD Θ (b_reg b) (b_atom b) A0 → SeedSet DD Θ (b_reg b) (b_atom b) N0 →
    StoreWF DD Θ ∅ C0 A0 N0 ∅ M0 [].
  Proof.
    intros HA HN.
    split_and!.
    - (* complete: [Σ = ∅] *) by intros l ?%not_elem_of_empty.
    - exact (init_creal _ _ _ _ _ _ Ha).
    - exact (init_allocwf _ _ _ _ _ _ Ha A0 N0 HA HN).
    - by destruct (init_nursery _ _ _ _ _ _ Ha N0 HN).
    - apply (init_claimswalk P b Θ).
    - (* claims-cover: no written index of [ε] *) intros ρ i _ Hi. rewrite written_at_nil in Hi. set_solver.
    - (* claims-disjoint: [U = ∅] *) by intros l1 l2 X1 X2 ?%not_elem_of_empty.
    - (* chains *) split_and!.
      + intros x y cx cy Hx Hy Hp Hcx Hcy. pose proof (icfg_seed_same_pos _ _ _ HN Hx Hy Hp) as <-.
        rewrite (icfg_M0_unique _ _ _ Hcy Hcx). split; [|done]. intros _. by apply FieldJoined_refl.
      + intros x l1 l2 le1 le2 _ Hl1. apply lookup_singleton_Some in Hl1 as [_ <-]. done.
      + intros R π E _ _. apply (init_no_source b).
    - (* entry-max *) intros R π E x cx cE Ho Hx Hp Hcx HcE.
      destruct (icfg_obs _ _ _ _ HA Ho) as (-> & -> & _). destruct (icfg_seed _ _ HN Hx) as (π' & _ & ->).
      simpl in Hp. injection Hp as ->. by rewrite (icfg_M0_unique _ _ _ Hcx HcE).
    - (* node-order: [U = ∅] *) by intros lu c τ c' t0 t' ?%not_elem_of_empty.
    - (* cursor-cut: no written index of [ε] *) intros lx c τ π1 π3 k1 k2 i1 i2 _ _ _ _ _ _ _ Hi1.
      rewrite written_at_nil in Hi1. set_solver.
    - (* straddler: the entry is the spanning member, its own root *) intros R π E x Ho Hx Hp _.
      destruct (icfg_obs _ _ _ _ HA Ho) as (-> & -> & _). destruct (icfg_seed _ _ HN Hx) as (π' & _ & ->).
      simpl in Hp. injection Hp as ->. apply (init_chainroot b).
    - (* member-front: the member is the entry; equal indices at every path *)
      intros R π E lx Ho Hlx Hp _. destruct (icfg_obs _ _ _ _ HA Ho) as (-> & -> & Hπ).
      apply elem_of_union in Hlx as [Hlx|Hlx]; [|by apply not_elem_of_empty in Hlx].
      destruct (icfg_seed _ _ HN Hlx) as (π' & _ & ->). simpl in Hp. injection Hp as ->.
      destruct (proj2 (proj_defined_iff _ _ π (zero_IsCursor P b Θ t τ̂ Ω' Ha)) Hπ) as [c Hc].
      assert (Hres : MRes DD Θ M0 (MkLoc (b_atom b) (MkPos (b_reg b) π)) c).
      { apply (init_resolve _ _ _ _ _ _ Ha). split_and!; done. }
      assert (HE : MkLoc (b_atom b) (MkPos (b_reg b) π) ∈ N0).
      { apply HN. exists π. split; [|done]. exists (b_ty b). split; [apply icfg_boot|done]. }
      split; [exists c, c; split; [by left|by apply Front_pending]|].
      intros cb cf τ π' Hb Hf (τR & HL & Ht) Hπ'. simpl in HL. rewrite icfg_boot in HL. injection HL as <-.
      (* the boundary and the frontier are the member's resolution *)
      destruct Hb as [[_ Hb]|[Hb _]]; [|by apply not_elem_of_empty in Hb]. rewrite (icfg_M0_unique _ _ _ Hb Hres).
      destruct Hf as (c0 & Hc0 & [(HnN & _)|(_ & ->)]); [done|]. rewrite (icfg_M0_unique _ _ _ Hc0 Hres).
      assert (Hp' : PathOf DD (b_ty b) (π ++ π')) by (by eapply PathOf_app).
      pose proof (IsZeroCursor_root_at _ _ _ (zero_IsZero P b Θ t τ̂ Ω' Ha) Hp') as H0.
      unfold root_at in H0 |- *. rewrite proj_app, Hc in H0. simpl in H0. exists 0, 0. done.
    - (* nursery-cross: the strict antecedent cannot hold *)
      intros x y cx cy τ π1 π3 kx1 ky1 kx2 ky2 Hx Hy Hp Hcx Hcy _ _ _ Hk1 Hk1' _ _ Hlt.
      pose proof (icfg_seed_same_pos _ _ _ HN Hx Hy Hp) as <-. rewrite (icfg_M0_unique _ _ _ Hcy Hcx) in Hk1'.
      rewrite Hk1 in Hk1'. injection Hk1' as ->. lia.
  Qed.

  Lemma init_aofsort A0 : StartedOnly DD Θ (b_reg b) (b_atom b) A0 → AOfSort DD Θ A0.
  Proof.
    intros (τR & HL & HA). rewrite icfg_boot in HL. injection HL as <-. symmetry in HA.
    apply (proj1 (AOfSort_proper _ _ HA)). intros R f Hf. apply lookup_singleton_Some in Hf as [<- [= <-]].
    exists (b_ty b). split; [apply icfg_boot|]. intros π. unfold fam_const.
    destruct (decide (PathOf DD (b_ty b) π)) as [Hp|Hp]; split; [intros _; done|intros _; by eexists|by intros []|done].
  Qed.

  (** lem:initial-cfgwf at the witness: its main premise is the
      configuration's derivation. *)
  Theorem lem_initial_cfgwf_at :
    ∃ ks k A0 N0 Oc,
      t = RNode (MkTLabel (RProgram (b_reg b) (b_atom b)) (JProg (MkPrJ Θ P τ̂ Ω'))) ks ∧
      ks !! length FD = Some k ∧
      CfgWFAt DD FD b Θ [] M0 (top_main P) (lty_ty τ̂) k G0 (MkAlCtx A0 N0 ∅) (lty_loc τ̂) Oc ∧
      AlCtxEq Oc Ω' ∧ StartedOnly DD Θ (b_reg b) (b_atom b) A0 ∧ SeedSet DD Θ (b_reg b) (b_atom b) N0.
  Proof.
    destruct (init_main _ _ _ _ _ _ Ha)
      as (ks & k & A0 & N0 & Oc & Ht & Hk & Hv & Hc & Hcc & Hres & _ & _ & Hadq & Hdis & HA & HN).
    assert (HO : AlCtxEq Oc Ω').
    { destruct (init_premises _ _ _ _ _ _ Ha) as (ks2 & k2 & A2 & N2 & O2 & Ht2 & _ & Hk2 & _ & Hc2 & _ & _ & HO2).
      rewrite Ht in Ht2. injection Ht2 as <-. rewrite Hk in Hk2. injection Hk2 as <-. rewrite Hc in Hc2.
      injection Hc2 as _ _ <-. done. }
    exists ks, k, A0, N0, Oc. split; [done|]. split; [done|]. split; [|done].
    assert (Hsb : SinglyBound P b) by (by destruct Ha as (_ & _ & ? & _)).
    assert (Hη : MkLTy (lty_ty τ̂) (lty_loc τ̂) = τ̂) by (by destruct τ̂).
    unfold CfgWFAt. rewrite Hη. refine (conj eq_refl (conj Hv (conj Hc (conj Hdis (conj Hsb _))))). split_and!.
    - exact (init_grounded _ _ _ _ _ _ Ha A0 N0 HA HN).
    - split_and!.
      + by destruct (init_store P b Θ) as (_ & ? & _).
      + apply (init_wfdecl _ _ _ _ _ _ Ha).
      + simpl. by apply init_storewf.
      + by apply (init_adequate_noresult P b Θ t τ̂ Ω').
    - exists z. apply (init_resolve _ _ _ _ _ _ Ha). split_and!; [done|constructor|done].
    - split_and!; [apply (init_keys_typed _ _ _ _ _ _ Ha)|apply init_atoms|by apply init_aofsort|].
      (* the output allocation environment is of its sort *)
      pose proof (output_aofsort (FD := FD) k Hv Hcc) as Ho. rewrite Hc in Ho. apply Ho. by apply init_aofsort.
  Qed.

  (** At the witness: [⊢ ⟨Θ_{P;b}; ε; M_0; e_0⟩ : τ], [τ] the program's result type. *)
  Theorem lem_initial_cfgwf : CfgWF DD FD b Θ [] M0 (top_main P) (lty_ty τ̂).
  Proof.
    split_and!.
    - apply (init_wfdecl _ _ _ _ _ _ Ha).
    - by destruct (admitted_inv _ _ _ _ _ _ Ha) as (_ & _ & _ & _ & _ & _ & _ & _ & ? & _).
    - destruct lem_initial_cfgwf_at as (ks & k & A0 & N0 & Oc & _ & _ & H & _). by exists k, G0, (MkAlCtx A0 N0 ∅), (lty_loc τ̂), Oc.
  Qed.

  (** The write-log consequence: [ε : WLog(AllocatedPositions(M_0))]. *)
  Corollary initial_wlog : WLog (AllocPos DD Θ M0) [].
  Proof. destruct lem_initial_cfgwf_at as (ks & k & A0 & N0 & Oc & _ & _ & H & _). by eapply CfgWFAt_wlog. Qed.
End init.

(** At admission: [Θ_{P;b}] exists, the program has a judgment at it with
    result [τ̂], and the initial configuration is well formed at [τ̂]'s
    type. *)
Corollary lem_initial_cfgwf_admitted P b :
  IsAdmitted P b →
  ∃ Θ τ̂ Ω', program_theta P b = Some Θ ∧ Typing (top_decls P) (top_funs P) (JProg (MkPrJ Θ P τ̂ Ω')) ∧
    CfgWF (top_decls P) (top_funs P) b Θ [] (init_menv (top_decls P) b) (top_main P) (lty_ty τ̂).
Proof.
  intros (Θ & t & τ̂ & Ω' & Ha). exists Θ, τ̂, Ω'. split_and!.
  - by destruct Ha as (_ & _ & _ & ? & _).
  - by eapply admitted_typing.
  - by eapply lem_initial_cfgwf.
Qed.
