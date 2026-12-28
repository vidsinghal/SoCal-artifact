(** * The constructor transition: T-DataConstructor's interface and the D-DataConstructor append

    The setting fixed before lem:writeonce-datacon in [socal-design.tex]
    ("Fix that instance J …"), as separate statements: the static instance
    [J], the store facts each item needs from the input invariants, the
    store [S⁺ = S · (R.π[i], K)], and the D-DataConstructor step itself.
    Lean has no one counterpart: [dc_where] ([Results/DCSetup.lean]) reads
    the same where-clause (in part, at a [HasType] derivation), and
    [lem_writeonce_datacon] its append inline.

    - The static interface, at a [Rule_Data] instance at the input
      [Γ;Σ;C], [A;N;U] and the outputs [A';N';U']: the destination [l]
      ([ρ = loc_pos l], [L = loc_atom l]), [τ = lty_ty t],
      [m = num_factored τs τ], [p = |τs| − m]; the factored-field links,
      the [advanceTags] and [after] links, the entry observation; the
      consumed set [K_J] ([dc_consumed]); [N'] exactly as [Rule_Data]
      writes it, its third subtraction [N_r] being [dc_Nr]; [U'] as
      [(U − K_J) ∪ {l}]; [N' ⊆ N]; [A'] the descendant override.
    - The store facts: [l ∈ N]; with [MWF] and swf:nursery the unique
      resolution [M(l) = ⟨i⟩ CF] and [R.π[i] ∉ addrs S] (derived); with
      swf:claims-walk, [l ∉ U], so [K_J ∩ U' = ∅].
    - The append: [addrs S⁺ = addrs S ∪ {R.π[i]}], [written_at] gains [i]
      at [ρ] and nothing elsewhere; at a write log, [S⁺] is a write log at
      the same allocated positions, extends [S], stamps [R.π[i]] with
      [|S|] and tags it [K].
    - The step: a [BasicStep] at [K(l, v⃗)] leaves [Θ] and [M], returns
      [l], and its store is [S⁺] at the [i] of the resolution
      ([dc_step], [dc_step_rule]).
    - Kept explicit: the allocated positions do not change
      ([dc_step_allocpos]); the written addresses gain exactly one
      ([dc_step_rule]); the destination leaves pending and enters
      consumable ([dc_dest_moves]); set membership and write status are
      different facts ([dc_dest_status]: [l ∈ U'] while [R.π[i]] is
      unwritten in [S], written in [S⁺]).

    No store invariant beyond what each statement names is assumed. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Results.Store Syntax Envs Resolve Results.Resolve Traversal
  Typing Chains Alloc Results.Alloc Dynamic Results.Dynamic Results.ChainWalk.

(** ** The consumed set and the recursive-pending set *)

(** [K_J = {L^{ρ.(K,j)} | 1 ≤ j ≤ m} ∪ {L'^ρ_t | 0 ≤ t ≤ p−1}], the
    child atoms [Ls'] being [L'_0 … L'_{p−1}]. *)
Definition dc_consumed (K : Con) (l : Loc) (m : nat) (Ls' : list Atom) (x : Loc) : Prop :=
  (∃ jj, 1 ≤ jj ∧ jj ≤ m ∧ x = MkLoc (loc_atom l) (pos_extend (loc_pos l) [MkKey K jj])) ∨
  (∃ a, a ∈ Ls' ∧ x = MkLoc a (loc_pos l)).

(** [N_r = {L^{ρ.(K',j').π'} | (K',j').π' ∈ paths(τ), K' ≠ K}]. *)
Definition dc_Nr (DD : Decls) (τ : Ty) (K : Con) (l : Loc) (x : Loc) : Prop :=
  ∃ K' j' π', PathOf DD τ (MkKey K' j' :: π') ∧ K' ≠ K ∧
    x = MkLoc (loc_atom l) (pos_extend (loc_pos l) (MkKey K' j' :: π')).

(** The twenty conjuncts of [Rule_Data], named [Hr1 … Hr20] in order. *)
Ltac dc_parts H :=
  let Hp := fresh "Hp" in pose proof H as Hp; hnf in Hp;
  destruct Hp as (Hr1 & Hr2 & Hr3 & Hr4 & Hr5 & Hr6 & Hr7 & Hr8 & Hr9 & Hr10 & Hr11 & Hr12 & Hr13 & Hr14 & Hr15 &
    Hr16 & Hr17 & Hr18 & Hr19 & Hr20).

(** ** The static interface *)

Section dc_static.
  Context {DD : Decls}.
  Context (τs : list Ty) (Ls Ls' : list Atom) (Θ : Theta) (Γ : TEnv) (Σ : LocSet) (C : CEnv) (A : AEnv)
    (N U : LocSet) (K : Con) (l : Loc) (vs : list Val) (t : LTy) (A' : AEnv) (N' U' : LocSet).
  Context (Hr : Rule_Data DD τs Ls Ls'
    (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K l vs) t (MkAlCtx A' N' U'))).

  Local Notation ρ := (loc_pos l).
  Local Notation L := (loc_atom l).
  Local Notation τ := (lty_ty t).
  Local Notation m := (num_factored τs (lty_ty t)).
  Local Notation p := (length τs - num_factored τs (lty_ty t)).

  Lemma dc_loc : lty_loc t = l.
  Proof. dc_parts Hr. exact Hr1. Qed.

  Lemma dc_counts :
    InCtors DD τ K τs ∧ TyAt DD Θ ρ τ ∧ length vs = length τs ∧ length Ls = m ∧ length Ls' = p.
  Proof.
    destruct (rule_data_inv _ _ _ _ _ _ _ _ _ _ _ Hr) as (? & ? & ? & ? & ? & _). split_and!; done.
  Qed.

  (** [C(L_j^ρ) = advanceField(L_{j−1}^ρ, K, j, τ'_j@L^{ρ.(K,j)})], [L_0 = L]. *)
  Lemma dc_field_links : ∀ jj, 1 ≤ jj → jj ≤ m →
    ∃ aj aj1 τj, (L :: Ls) !! jj = Some aj ∧ (L :: Ls) !! (jj - 1) = Some aj1 ∧ τs !! (jj - 1) = Some τj ∧
      C !! MkLoc aj ρ = Some (LAdvField (MkLoc aj1 ρ) K jj (MkLTy τj (MkLoc L (pos_extend ρ [MkKey K jj])))).
  Proof. apply (rule_data_inv _ _ _ _ _ _ _ _ _ _ _ Hr). Qed.

  Lemma dc_tags_link : p > 0 → ∃ a0 am, Ls' !! 0 = Some a0 ∧ (L :: Ls) !! m = Some am ∧
    C !! MkLoc a0 ρ = Some (LAdvTags (MkLoc am ρ) K).
  Proof. apply (rule_data_inv _ _ _ _ _ _ _ _ _ _ _ Hr). Qed.

  Lemma dc_after_links : ∀ k, 1 ≤ k → k ≤ p - 1 → ∃ ak ak1, Ls' !! k = Some ak ∧ Ls' !! (k - 1) = Some ak1 ∧
    C !! MkLoc ak ρ = Some (LAfter (MkLTy τ (MkLoc ak1 ρ))).
  Proof. apply (rule_data_inv _ _ _ _ _ _ _ _ _ _ _ Hr). Qed.

  Lemma dc_dest_N : l ∈ N.
  Proof. apply (rule_data_inv _ _ _ _ _ _ _ _ _ _ _ Hr). Qed.

  Lemma dc_dest_not_fieldlink : ¬ InFieldLinks C l.
  Proof. dc_parts Hr. exact Hr11. Qed.

  (** Every [L_j^ρ], [0 ≤ j ≤ m], is pending. *)
  Lemma dc_chain_N : ∀ j a, (L :: Ls) !! j = Some a → MkLoc a ρ ∈ N.
  Proof.
    destruct (rule_data_inv _ _ _ _ _ _ _ _ _ _ _ Hr) as (_ & _ & _ & HLs & _ & _ & _ & _ & HlN & HLsN & _).
    intros [|j] a Hj; simpl in Hj.
    - injection Hj as <-. by rewrite cw_loc_eta.
    - apply (HLsN (S j) a); [lia| |by replace (S j - 1) with j by lia]. apply lookup_lt_Some in Hj. lia.
  Qed.

  (** The entry: [A(ρ) = L'^ρ_{p−1}] where [p > 0]; [A(ρ) = L_m^ρ ∈ N]
      where [p = 0]. *)
  Lemma dc_entry :
    (p > 0 → ∃ a, Ls' !! (p - 1) = Some a ∧ ObsAt DD Θ A ρ (OLoc (MkLoc a ρ))) ∧
    (p = 0 → ∃ a, (L :: Ls) !! m = Some a ∧ ObsAt DD Θ A ρ (OLoc (MkLoc a ρ)) ∧ MkLoc a ρ ∈ N).
  Proof.
    destruct (rule_data_inv _ _ _ _ _ _ _ _ _ _ _ Hr) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ? & ? & _).
    by split.
  Qed.

  Lemma dc_field_U : ∀ jj, 1 ≤ jj → jj ≤ m → MkLoc L (pos_extend ρ [MkKey K jj]) ∈ U.
  Proof. dc_parts Hr. exact Hr16. Qed.

  Lemma dc_self_U : ∀ tt a, Ls' !! tt = Some a → MkLoc a ρ ∈ U.
  Proof. apply (rule_data_inv _ _ _ _ _ _ _ _ _ _ _ Hr). Qed.

  (** [K_J ⊆ U]. *)
  Lemma dc_consumed_U x : dc_consumed K l m Ls' x → x ∈ U.
  Proof.
    intros [(jj & H1 & H2 & ->)|(a & Ha & ->)]; [by apply dc_field_U|].
    apply elem_of_list_lookup in Ha as [tt Ha]. by apply (dc_self_U tt).
  Qed.

  (** [A' = A[R ↦ descOverride(A(R), R, π, L)]], up to [AEnvEq]. *)
  Lemma dc_A' : opt_rel AEnvEq (a_desc DD Θ A (pos_region ρ) (pos_path ρ) L) (Some A').
  Proof. dc_parts Hr. exact Hr18. Qed.

  (** [N' = N − {L^ρ} − {L_j^ρ | 1 ≤ j ≤ m} − N_r], exactly. *)
  Lemma dc_N' x : x ∈ N' ↔ x ∈ N ∧ x ≠ l ∧ (∀ a, a ∈ Ls → x ≠ MkLoc a ρ) ∧ ¬ dc_Nr DD τ K l x.
  Proof. dc_parts Hr. exact (Hr19 x). Qed.

  Lemma dc_N'_sub x : x ∈ N' → x ∈ N.
  Proof. by intros [? _]%dc_N'. Qed.

  (** [U' = (U − K_J) ∪ {L^ρ}]. *)
  Lemma dc_U' x : x ∈ U' ↔ (x ∈ U ∧ ¬ dc_consumed K l m Ls' x) ∨ x = l.
  Proof.
    dc_parts Hr. rewrite Hr20. unfold dc_consumed. split.
    - intros [(HxU & Hf & Hs)| ->]; [left|by right]. split; [done|].
      intros [(jj & H1 & H2 & ->)|(a & Ha & ->)]; [by apply (Hf jj)|by apply (Hs a)].
    - intros [(HxU & Hn)| ->]; [left|by right]. split_and!; [done| |].
      + intros jj H1 H2 ->. apply Hn. left. eauto.
      + intros a Ha ->. apply Hn. right. eauto.
  Qed.

  Lemma dc_dest_U' : l ∈ U'.
  Proof. apply dc_U'. by right. Qed.

  Lemma dc_dest_not_N' : l ∉ N'.
  Proof. intros (_ & Hne & _)%dc_N'. done. Qed.

  (** No [L_j^ρ], [0 ≤ j ≤ m], stays pending. *)
  Lemma dc_chain_not_N' j a : (L :: Ls) !! j = Some a → MkLoc a ρ ∉ N'.
  Proof.
    intros Hj (_ & Hne & HLs & _)%dc_N'. destruct j as [|j]; simpl in Hj.
    - injection Hj as <-. apply Hne. apply cw_loc_eta.
    - apply (HLs a); [by eapply elem_of_list_lookup_2|done].
  Qed.

  (** A consumed location in [U'] is the destination. *)
  Lemma dc_consumed_U' x : dc_consumed K l m Ls' x → x ∈ U' → x = l.
  Proof. intros Hc [[_ Hn]| ->]%dc_U'; [done|done]. Qed.

  (** ** Store facts at the input invariants *)

  Context (S : Store) (M : MEnv).

  (** The destination's resolution is unique, its root cell unwritten. *)
  Lemma dc_dest_res : MWF DD Θ M → Nursery DD Θ S M N →
    ∃ i CF, MRes DD Θ M l (CMk i CF) ∧ (∀ c, MRes DD Θ M l c → c = CMk i CF) ∧ MkAddr ρ i ∉ addrs S.
  Proof.
    intros [_ Hu] Hn. destruct (Hn l dc_dest_N) as ([i CF] & Hc & Hun). exists i, CF. split_and!; [done| |].
    - intros c Hc'. eapply MRes_functional; [apply Hu|done|done].
    - by rewrite <-written_at_spec.
  Qed.

  Lemma dc_dest_fresh i CF : MWF DD Θ M → Nursery DD Θ S M N → MRes DD Θ M l (CMk i CF) → MkAddr ρ i ∉ addrs S.
  Proof.
    intros HM Hn Hc. destruct (dc_dest_res HM Hn) as (i' & CF' & _ & Hun & Hfr).
    apply Hun in Hc. by injection Hc as -> _.
  Qed.

  Lemma dc_dest_not_U : MWF DD Θ M → Nursery DD Θ S M N → ClaimsWalk DD Θ S M U → l ∉ U.
  Proof. intros [_ Hu] Hn Hw. by eapply Nursery_ClaimsWalk_disjoint; [apply Hu|apply Hn|apply Hw|apply dc_dest_N]. Qed.

  (** [K_J ∩ U' = ∅]: the destination is not consumed, being outside [U]. *)
  Lemma dc_consumed_not_U' x : MWF DD Θ M → Nursery DD Θ S M N → ClaimsWalk DD Θ S M U →
    dc_consumed K l m Ls' x → x ∉ U'.
  Proof.
    intros HM Hn Hw Hc Hx. pose proof (dc_consumed_U' x Hc Hx) as ->.
    by apply (dc_dest_not_U HM Hn Hw), dc_consumed_U.
  Qed.

  (** The destination leaves pending and enters consumable. *)
  Lemma dc_dest_moves : MWF DD Θ M → Nursery DD Θ S M N → ClaimsWalk DD Θ S M U →
    l ∈ N ∧ l ∉ N' ∧ l ∉ U ∧ l ∈ U'.
  Proof.
    intros HM Hn Hw. split_and!; [apply dc_dest_N|apply dc_dest_not_N'|by apply dc_dest_not_U|apply dc_dest_U'].
  Qed.
End dc_static.

(** ** The append [S⁺ = S · (ρ[i], K)] *)

Lemma dc_append_addrs S ρ i K b : b ∈ addrs (snoc S (MkAddr ρ i) K) ↔ b ∈ addrs S ∨ b = MkAddr ρ i.
Proof. apply elem_of_addrs_snoc. Qed.

Lemma dc_append_addrs_eq S a K : addrs (snoc S a K) = addrs S ++ [a].
Proof. apply addrs_snoc. Qed.

Lemma dc_append_cells S a K : length (snoc S a K) = 1 + length S.
Proof. unfold snoc. rewrite length_app. simpl. lia. Qed.

Lemma dc_append_written S ρ i K ρ' j :
  j ∈ written_at (snoc S (MkAddr ρ i) K) ρ' ↔ j ∈ written_at S ρ' ∨ (ρ' = ρ ∧ j = i).
Proof.
  rewrite !written_at_spec, elem_of_addrs_snoc. split.
  - intros [H|H]; [by left|]. injection H as -> ->. by right.
  - intros [H|[-> ->]]; [by left|by right].
Qed.

(** [written_at] at [ρ] gains [i] ... *)
Lemma dc_append_written_at S ρ i K : written_at (snoc S (MkAddr ρ i) K) ρ = {[i]} ∪ written_at S ρ.
Proof.
  apply set_eq. intros j. rewrite elem_of_union, elem_of_singleton, dc_append_written. naive_solver.
Qed.

(** ... and nothing elsewhere. *)
Lemma dc_append_written_other S ρ i K ρ' : ρ' ≠ ρ → written_at (snoc S (MkAddr ρ i) K) ρ' = written_at S ρ'.
Proof. intros Hne. apply set_eq. intros j. rewrite dc_append_written. naive_solver. Qed.

Section dc_append.
  Context {DD : Decls}.
  Context (τs : list Ty) (Ls Ls' : list Atom) (Θ : Theta) (Γ : TEnv) (Σ : LocSet) (C : CEnv) (A : AEnv)
    (N U : LocSet) (K : Con) (l : Loc) (vs : list Val) (t : LTy) (A' : AEnv) (N' U' : LocSet).
  Context (Hr : Rule_Data DD τs Ls Ls'
    (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K l vs) t (MkAlCtx A' N' U'))).
  Context (S : Store) (M : MEnv) (HM : MWF DD Θ M) (Hn : Nursery DD Θ S M N).

  Local Notation ρ := (loc_pos l).

  (** The append the write-log conditions admit, at the destination's
      resolution: [M] is unchanged, so the allocated positions are. *)
  Theorem dc_append i CF :
    WLog (AllocPos DD Θ M) S → MRes DD Θ M l (CMk i CF) →
    MkAddr ρ i ∉ addrs S ∧ AllocPos DD Θ M ρ ∧ WLog (AllocPos DD Θ M) (snoc S (MkAddr ρ i) K) ∧
    Extends S (snoc S (MkAddr ρ i) K) ∧ Stamp (snoc S (MkAddr ρ i) K) (MkAddr ρ i) (length S) ∧
    TagAt (snoc S (MkAddr ρ i) K) ρ i K.
  Proof.
    intros Hwl Hc.
    pose proof (dc_dest_fresh _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr S M i CF HM Hn Hc) as Hfr.
    assert (Hal : AllocPos DD Θ M ρ) by (exists (loc_atom l), (CMk i CF); by rewrite cw_loc_eta).
    assert (Hwl' : WLog (AllocPos DD Θ M) (snoc S (MkAddr ρ i) K)) by (apply WLog_snoc; split_and!; done).
    split_and!; try done.
    - by apply Extends_snoc.
    - apply Stamp_snoc_last.
    - split; [apply Hwl'|]. exists (length S). unfold snoc. by rewrite lookup_app_r, Nat.sub_diag by lia.
  Qed.

  (** Set membership is not the root cell's write status: the rule puts
      [l] in [U'] while [R.π[i]] is unwritten in [S]; the append writes
      it. *)
  Lemma dc_dest_status i CF : ClaimsWalk DD Θ S M U → MRes DD Θ M l (CMk i CF) →
    l ∉ U ∧ l ∈ U' ∧ i ∉ written_at S ρ ∧ i ∈ written_at (snoc S (MkAddr ρ i) K) ρ.
  Proof.
    intros Hw Hc. split_and!.
    - exact (dc_dest_not_U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr S M HM Hn Hw).
    - exact (dc_dest_U' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr).
    - rewrite written_at_spec. exact (dc_dest_fresh _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr S M i CF HM Hn Hc).
    - apply dc_append_written. by right.
  Qed.
End dc_append.

(** ** The D-DataConstructor step *)

Section dc_step.
  Context {DD : Decls} {FD : list FunDecl}.

  Lemma dc_step_inv Θ S M E K l vs Θ' S' M' r' :
    BasicStep DD FD Θ S M E (EData K l vs) Θ' S' M' r' →
    ∃ i CF, MRes DD Θ M l (CMk i CF) ∧ Θ' = Θ ∧ M' = M ∧ r' = EVal (VLoc l) ∧
      S' = snoc S (MkAddr (loc_pos l) i) K.
  Proof. intros (i & CF & ? & ? & ? & ? & ?)%inv_data. by exists i, CF. Qed.

  (** At a given resolution of the destination, the step's own store is
      the append at that resolution's root index. *)
  Lemma dc_step Θ S M E K l vs Θ' S' M' r' i CF :
    MWF DD Θ M → MRes DD Θ M l (CMk i CF) → BasicStep DD FD Θ S M E (EData K l vs) Θ' S' M' r' →
    Θ' = Θ ∧ M' = M ∧ r' = EVal (VLoc l) ∧ S' = snoc S (MkAddr (loc_pos l) i) K.
  Proof.
    intros [_ Hu] Hc (i' & CF' & Hc' & -> & -> & -> & ->)%dc_step_inv.
    pose proof (MRes_functional _ _ _ _ Hu Hc' Hc) as He. by injection He as -> ->.
  Qed.

  (** The allocated positions do not change. *)
  Lemma dc_step_allocpos Θ S M E K l vs Θ' S' M' r' :
    BasicStep DD FD Θ S M E (EData K l vs) Θ' S' M' r' → ∀ ρ', AllocPos DD Θ' M' ρ' ↔ AllocPos DD Θ M ρ'.
  Proof. intros (i & CF & _ & -> & -> & _)%dc_step_inv. done. Qed.

  (** The step at a T-DataConstructor instance at the input [N]: its
      store is [S⁺] at the destination's unique resolution, a write log at
      the unchanged allocated positions, gaining exactly the one address
      [R.π[i]], unwritten in [S]. *)
  Theorem dc_step_rule τs Ls Ls' Θ Γ Σ C A N U K l vs t A' N' U' S M E Θ' S' M' r' :
    Rule_Data DD τs Ls Ls' (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K l vs) t (MkAlCtx A' N' U')) →
    MWF DD Θ M → Nursery DD Θ S M N → WLog (AllocPos DD Θ M) S →
    BasicStep DD FD Θ S M E (EData K l vs) Θ' S' M' r' →
    ∃ i CF, MRes DD Θ M l (CMk i CF) ∧ (∀ c, MRes DD Θ M l c → c = CMk i CF) ∧
      Θ' = Θ ∧ M' = M ∧ r' = EVal (VLoc l) ∧ S' = snoc S (MkAddr (loc_pos l) i) K ∧
      MkAddr (loc_pos l) i ∉ addrs S ∧ addrs S' = addrs S ++ [MkAddr (loc_pos l) i] ∧
      (∀ ρ', AllocPos DD Θ' M' ρ' ↔ AllocPos DD Θ M ρ') ∧
      WLog (AllocPos DD Θ M) S' ∧ Extends S S' ∧ Stamp S' (MkAddr (loc_pos l) i) (length S) ∧
      TagAt S' (loc_pos l) i K.
  Proof.
    intros Hr HM Hn Hwl Hst.
    destruct (dc_dest_res _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr S M HM Hn) as (i & CF & Hc & Huniq & Hfr).
    pose proof (dc_step_allocpos _ _ _ _ _ _ _ _ _ _ _ Hst) as Hal.
    destruct (dc_step _ _ _ _ _ _ _ _ _ _ _ _ _ HM Hc Hst) as (-> & -> & -> & ->).
    destruct (dc_append _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr S M HM Hn i CF Hwl Hc)
      as (_ & _ & Hwl' & Hext & Hst' & Htag).
    exists i, CF. split_and!; try done. apply addrs_snoc.
  Qed.
End dc_step.
