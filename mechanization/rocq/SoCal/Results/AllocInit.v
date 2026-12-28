(** * Initialization instances of realization, allocation and frontiers

    At an admission witness [AdmittedWith P b Θ t τ̂ Ω'], for the main
    premise's own components ([init_main]): [C_0] with its one
    entry [L_b^{R_b} ↦ start R_b : τ_b], [A_0] (pointwise the constant family
    [L_b] at [R_b]) and [N_0] (the seed [{L_b^{R_b.π} | π ∈ paths(τ_b)}]), the
    bootstrap map [M_0] and the empty store [ε]:
    - [init_creal]: the Start entry is realized;
    - [init_allocwf]: allocation well-formedness, at every bootstrap path;
    - [init_nursery], [init_claimswalk]: pending members resolve at unwritten
      cells with root index 0; there is no consumable member;
    - [init_memboundary], [init_front], [init_front_entry]: each pending
      member's boundary and frontier is its resolved starting cursor;
    - [init_chains_first], [init_no_source], [init_chainroot], with the
      singleton chain [init_singleton_chain]: the chain facts swf:chains
      will read.

    These are prerequisites of lem:initial-cfgwf. def:storewf, def:wfinv,
    def:cfgwf and the lemma itself are not proved here. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs Resolve Results.Resolve StoreView Traversal
  Results.Traversal Deriv Chains Typing Results.Typing Admission Results.Admission Coherent Results.Coherent
  Results.Adequacy Results.InitPrereq Alloc Results.Alloc.

Section init.
  Context (P : Top) (b : Boot) (Θ : Theta) (t : rtree TLabel) (τ̂ : LTy) (Ω' : AlCtx).
  Context (Ha : AdmittedWith P b Θ t τ̂ Ω').

  Local Notation DD := (top_decls P).
  Local Notation C0 := ({[loc_root (b_atom b) (b_reg b) := LStart (b_reg b) (b_ty b)]} : CEnv).
  Local Notation M0 := (init_menv (top_decls P) b).
  Local Notation z := (zero_cursor (top_decls P) (b_ty b)).

  Lemma zero_IsZero : IsZeroCursor DD (b_ty b) z.
  Proof. by destruct (init_binding _ _ _ _ _ _ Ha) as (_ & _ & ? & _). Qed.

  Lemma zero_IsCursor : IsCursor DD (b_ty b) z.
  Proof. by destruct (init_binding _ _ _ _ _ _ Ha) as (_ & _ & _ & ?). Qed.

  (** Resolution at the bootstrap paths, with root index 0. *)
  Lemma init_resolve_path π :
    PathOf DD (b_ty b) π → ∃ c, MRes DD Θ M0 (MkLoc (b_atom b) (MkPos (b_reg b) π)) c ∧ cur_idx c = 0.
  Proof.
    intros Hp. destruct (proj2 (proj_defined_iff _ _ π zero_IsCursor) Hp) as [c Hc].
    exists c. split.
    - apply (init_resolve _ _ _ _ _ _ Ha). split_and!; done.
    - pose proof (IsZeroCursor_root_at _ _ _ zero_IsZero Hp) as H. unfold root_at in H. rewrite Hc in H.
      by injection H.
  Qed.

  (** The bootstrap Start entry is realized: every cursor of [M_0(L_b^{R_b})]
      is at index 0. *)
  Theorem init_creal : CReal DD Θ [] C0 M0.
  Proof.
    intros l le Hl. apply lookup_singleton_Some in Hl as [<- <-]. apply Realizes_Start_iff.
    split; [|reflexivity]. exists z. split.
    - apply (init_resolve _ _ _ _ _ _ Ha). split_and!; [done|constructor|done].
    - apply (AllZero_iff_IsZeroCursor (DD := DD) (b_ty b)); [apply zero_IsCursor|apply zero_IsZero].
  Qed.

  (** The empty store writes nothing; its maximum index is [-1]. *)
  Lemma written_at_nil ρ : written_at [] ρ = ∅.
  Proof. done. Qed.

  Lemma max_idx_nil ρ : max_idx [] ρ = (-1)%Z.
  Proof. done. Qed.

  (** Allocation well-formedness at the main premise's [A_0] and [N_0]. *)
  Theorem init_allocwf A0 N0 :
    StartedOnly DD Θ (b_reg b) (b_atom b) A0 → SeedSet DD Θ (b_reg b) (b_atom b) N0 →
    AllocWF DD Θ [] M0 A0 N0.
  Proof.
    intros (τR & HΘ & HA) HN. rewrite (init_theta_boot _ _ _ _ _ _ Ha) in HΘ. injection HΘ as <-.
    apply (AllocWF_proper _ _ _ _ _ HA). split.
    - intros R HR. apply lookup_singleton_Some in HR as [_ [=]].
    - intros R π E (τR & HL & Hp & [(HR & _)|(f & L & HR & Hf & HE)]).
      + apply lookup_singleton_Some in HR as [_ [=]].
      + apply lookup_singleton_Some in HR as [<- [= <-]]. apply fam_const_Some in Hf as [-> _].
        injection HE as ->. rewrite (init_theta_boot _ _ _ _ _ _ Ha) in HL. injection HL as <-.
        destruct (init_resolve_path π Hp) as (c & Hc & H0).
        destruct (PathOf_TypeAt _ _ Hp) as [τπ Ht].
        exists c, τπ. split_and!; [done|exists (b_ty b); split; [apply (init_theta_boot _ _ _ _ _ _ Ha)|done]| |].
        * intros Hn. exfalso. apply Hn, HN. exists π. split; [|done]. exists (b_ty b).
          split; [apply (init_theta_boot _ _ _ _ _ _ Ha)|done].
        * intros _. unfold EntryPending. rewrite H0, max_idx_nil. lia.
  Qed.

  (** Every pending member resolves, at root index 0, at an unwritten cell. *)
  Theorem init_nursery N0 :
    SeedSet DD Θ (b_reg b) (b_atom b) N0 →
    Nursery DD Θ [] M0 N0 ∧ ∀ l, l ∈ N0 → ∃ c, MRes DD Θ M0 l c ∧ cur_idx c = 0.
  Proof.
    intros HN. assert (H : ∀ l, l ∈ N0 → ∃ c, MRes DD Θ M0 l c ∧ cur_idx c = 0).
    { intros l Hl. apply HN in Hl as (π & (τR & HL & Hp) & ->).
      rewrite (init_theta_boot _ _ _ _ _ _ Ha) in HL. injection HL as <-. by apply init_resolve_path. }
    split; [|done]. intros l Hl. destruct (H l Hl) as (c & Hc & _). exists c. split; [done|].
    rewrite written_at_nil. set_solver.
  Qed.

  (** Every pending member's resolved cursor is at index 0 throughout: the
      zero cursor's projection. *)
  Theorem init_pending_allzero N0 :
    SeedSet DD Θ (b_reg b) (b_atom b) N0 → ∀ l, l ∈ N0 → ∃ c, MRes DD Θ M0 l c ∧ AllZero c.
  Proof.
    intros HN l Hl. apply HN in Hl as (π & (τR & HL & Hp) & ->).
    rewrite (init_theta_boot _ _ _ _ _ _ Ha) in HL. injection HL as <-.
    destruct (proj2 (proj_defined_iff _ _ π zero_IsCursor) Hp) as [c Hc]. exists c. split.
    - apply (init_resolve _ _ _ _ _ _ Ha). split_and!; done.
    - assert (Hz : AllZero z) by (apply (AllZero_iff_IsZeroCursor (DD := DD) (b_ty b)); [apply zero_IsCursor|apply zero_IsZero]).
      intros π' c' Hp'. apply (Hz (π ++ π')). by rewrite proj_app, Hc.
  Qed.

  Theorem init_claimswalk : ClaimsWalk DD Θ [] M0 ∅.
  Proof. by intros l ?%not_elem_of_empty. Qed.

  Lemma init_wo : WriteOnce [].
  Proof. constructor. Qed.

  Lemma init_atoms : MAtomsUnique M0.
  Proof. apply (init_atoms_unique P b). Qed.

  (** A pending member's boundary is its resolved starting cursor, and only
      that. *)
  Theorem init_memboundary N0 l c :
    SeedSet DD Θ (b_reg b) (b_atom b) N0 → l ∈ N0 → MemBoundary DD Θ [] M0 N0 ∅ l c ↔ MRes DD Θ M0 l c.
  Proof.
    intros HN Hl. split.
    - intros [[_ H]|[H _]]; [done|by apply not_elem_of_empty in H].
    - intros H. by left.
  Qed.

  (** A pending member's allocation frontier is its resolved starting
      cursor, and only that. *)
  Theorem init_front N0 l c :
    l ∈ N0 → Front DD Θ [] M0 N0 l c ↔ MRes DD Θ M0 l c.
  Proof.
    intros Hl. split.
    - intros (c0 & Hc0 & [(Hn & _)|(_ & ->)]); [done|done].
    - intros Hc. by apply Front_pending.
  Qed.

  (** At every bootstrap path, the allocation entry is pending, and its
      frontier is the zero cursor's projection there. *)
  Theorem init_front_entry N0 π :
    SeedSet DD Θ (b_reg b) (b_atom b) N0 → PathOf DD (b_ty b) π →
    MkLoc (b_atom b) (MkPos (b_reg b) π) ∈ N0 ∧
    ∃ c, proj z π = Some c ∧ Front DD Θ [] M0 N0 (MkLoc (b_atom b) (MkPos (b_reg b) π)) c ∧ cur_idx c = 0.
  Proof.
    intros HN Hp. assert (Hin : MkLoc (b_atom b) (MkPos (b_reg b) π) ∈ N0).
    { apply HN. exists π. split; [|done]. exists (b_ty b). split; [apply (init_theta_boot _ _ _ _ _ _ Ha)|done]. }
    split; [done|]. destruct (proj2 (proj_defined_iff _ _ π zero_IsCursor) Hp) as [c Hc].
    exists c. split_and!; [done| |].
    - apply (init_front N0); [done|]. apply (init_resolve _ _ _ _ _ _ Ha). split_and!; done.
    - pose proof (IsZeroCursor_root_at _ _ _ zero_IsZero Hp) as H. unfold root_at in H. rewrite Hc in H.
      by injection H.
  Qed.

  (** ** Chain facts *)

  Lemma C0_no_fieldlinks l : ¬ InFieldLinks C0 l.
  Proof. intros (l' & K & j & t0 & Hl). apply lookup_singleton_Some in Hl as [_ [=]]. Qed.

  (** Every location is its own chain root at [C_0]. *)
  Theorem init_chainroot l : ChainRoot C0 l l.
  Proof. constructor. apply C0_no_fieldlinks. Qed.

  (** No entry of [C_0] names a location: [Sources(C_0) = ∅]. *)
  Theorem init_no_source l : ¬ InSources C0 l.
  Proof. intros (l1 & le & Hl & Hs). apply lookup_singleton_Some in Hl as [_ <-]. done. Qed.

  Theorem init_singleton_chain l : PosChain C0 (loc_pos l) [l] ∧ FieldJoined C0 (loc_pos l) l l.
  Proof. split; [by apply PosChain_singleton|by apply FieldJoined_refl]. Qed.

  (** swf:chains' first conjunct at [N_0]: two pending members at one
      position are one location, so both sides hold. *)
  Theorem init_chains_first N0 x y :
    SeedSet DD Θ (b_reg b) (b_atom b) N0 → x ∈ N0 → y ∈ N0 → loc_pos x = loc_pos y →
    x = y ∧ FieldJoined C0 (loc_pos x) x y.
  Proof.
    intros HN Hx Hy Hp. apply HN in Hx as (π & _ & ->), Hy as (π' & _ & ->). simpl in Hp. injection Hp as ->.
    split; [done|]. by apply FieldJoined_refl.
  Qed.
End init.

(** The initialization instances at the witness's own main premise. *)
Corollary init_alloc_prerequisites P b Θ t τ̂ Ω' :
  AdmittedWith P b Θ t τ̂ Ω' →
  ∃ ks k A0 N0 Oc,
    t = RNode (MkTLabel (RProgram (b_reg b) (b_atom b)) (JProg (MkPrJ Θ P τ̂ Ω'))) ks ∧
    ks !! length (top_funs P) = Some k ∧
    tconcl k = JExp (MkEJ Θ (MkTyCtx ∅ ∅ {[loc_root (b_atom b) (b_reg b) := LStart (b_reg b) (b_ty b)]})
                       (MkAlCtx A0 N0 ∅) (top_main P) τ̂ Oc) ∧
    CReal (top_decls P) Θ [] {[loc_root (b_atom b) (b_reg b) := LStart (b_reg b) (b_ty b)]} (init_menv (top_decls P) b) ∧
    AllocWF (top_decls P) Θ [] (init_menv (top_decls P) b) A0 N0 ∧
    Nursery (top_decls P) Θ [] (init_menv (top_decls P) b) N0 ∧
    ClaimsWalk (top_decls P) Θ [] (init_menv (top_decls P) b) ∅ ∧
    (∀ l c, l ∈ N0 → MemBoundary (top_decls P) Θ [] (init_menv (top_decls P) b) N0 ∅ l c ↔
                     MRes (top_decls P) Θ (init_menv (top_decls P) b) l c) ∧
    (∀ l c, l ∈ N0 → Front (top_decls P) Θ [] (init_menv (top_decls P) b) N0 l c ↔
                     MRes (top_decls P) Θ (init_menv (top_decls P) b) l c) ∧
    StartedOnly (top_decls P) Θ (b_reg b) (b_atom b) A0 ∧ SeedSet (top_decls P) Θ (b_reg b) (b_atom b) N0 ∧
    (∀ π, PathOf (top_decls P) (b_ty b) π →
       MkLoc (b_atom b) (MkPos (b_reg b) π) ∈ N0 ∧
       ∃ c, proj (zero_cursor (top_decls P) (b_ty b)) π = Some c ∧
         Front (top_decls P) Θ [] (init_menv (top_decls P) b) N0 (MkLoc (b_atom b) (MkPos (b_reg b) π)) c ∧
         cur_idx c = 0) ∧
    (∀ x y, x ∈ N0 → y ∈ N0 → loc_pos x = loc_pos y →
       x = y ∧ FieldJoined {[loc_root (b_atom b) (b_reg b) := LStart (b_reg b) (b_ty b)]} (loc_pos x) x y) ∧
    (∀ l, ¬ InSources {[loc_root (b_atom b) (b_reg b) := LStart (b_reg b) (b_ty b)]} l) ∧
    (∀ l, ChainRoot {[loc_root (b_atom b) (b_reg b) := LStart (b_reg b) (b_ty b)]} l l) ∧
    (∀ l, l ∈ N0 → ∃ c, MRes (top_decls P) Θ (init_menv (top_decls P) b) l c ∧ cur_idx c = 0 ∧ AllZero c) ∧
    MAtomsUnique (init_menv (top_decls P) b) ∧ WriteOnce [].
Proof.
  intros Ha. destruct (init_main _ _ _ _ _ _ Ha) as (ks & k & A0 & N0 & Oc & Ht & Hk & _ & Hc & _ & _ & _ & _ & _ & _ & HA & HN).
  exists ks, k, A0, N0, Oc. split_and!; try done.
  - exact (init_creal _ _ _ _ _ _ Ha).
  - exact (init_allocwf _ _ _ _ _ _ Ha A0 N0 HA HN).
  - by destruct (init_nursery _ _ _ _ _ _ Ha N0 HN).
  - intros l c Hl. by eapply init_memboundary.
  - intros l c Hl. by eapply init_front.
  - intros π Hp. exact (init_front_entry _ _ _ _ _ _ Ha N0 π HN Hp).
  - intros x y Hx Hy Hp. by eapply init_chains_first.
  - intros l. apply init_no_source.
  - intros l. apply init_chainroot.
  - intros l Hl. destruct (init_pending_allzero _ _ _ _ _ _ Ha N0 HN l Hl) as (c0 & Hc0 & Hz).
    exists c0. split_and!; [done|by apply (Hz [] c0)|done].
  - apply init_atoms.
  - apply init_wo.
Qed.
