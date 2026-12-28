(** * Exact decision procedures for paths, types at paths and descendants

    [TypeOfField], [TypeAt], [PathOf] and [Desc] are decidable for arbitrary
    declarations, with no hypothesis: [type_at_exact] checks [TypeOfField]'s
    own uniqueness clause at every step ([TypeOfField_dec]).
    [SoCal.Layout]'s [type_at] is exact only under name uniqueness; these
    are what the production allocation operations of [SoCal.Envs] use, so
    that they are defined for declarations [⊢data] does not constrain. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout.

(** A decision procedure transported along an equivalence. *)
Definition dec_iff {P Q : Prop} (H : P ↔ Q) (d : Decision Q) : Decision P :=
  match d with left q => left (proj2 H q) | right nq => right (λ p, nq (proj1 H p)) end.

Section decide.
  Context (DD : Decls).

  (** The declared entries of constructor [K], in declaration order. *)
  Definition entries_of (K : Con) : list (Ty * (Con * list Ty)) :=
    filter (λ e : Ty * (Con * list Ty), e.2.1 = K) (ctor_entries DD).

  (** [TypeOfField(K, j) = τ'], decided: the first entry of [K] is its only
      entry (up to equality), and its [j]-th field is [τ']. *)
  Definition tof_cond (K : Con) (j : nat) (τ' : Ty) : Prop :=
    match head (entries_of K) with
    | Some e => Forall (λ e', e' = e) (entries_of K) ∧ 1 ≤ j ∧ e.2.2 !! (j - 1) = Some τ'
    | None => False
    end.

  #[global] Instance tof_cond_dec K j τ' : Decision (tof_cond K j τ').
  Proof. unfold tof_cond. destruct (head (entries_of K)); apply _. Defined.

  (** [TypeOfField] read off the first entry, exactly, with no
      hypothesis. *)
  Definition tof_exact (K : Con) (j : nat) : option Ty :=
    match head (entries_of K) with
    | Some e => if decide (Forall (λ e', e' = e) (entries_of K) ∧ 1 ≤ j) then e.2.2 !! (j - 1) else None
    | None => None
    end.

  (** [typeAt(τ, π)], computed exactly: the factored-position test and the
      exact field lookup at every step. *)
  Fixpoint type_at_exact (τ : Ty) (π : Path) : option Ty :=
    match π with
    | [] => Some τ
    | κ :: π' =>
        if decide (κ ∈ (fac_keys DD τ).*1) then tof_exact (kcon κ) (kidx κ) ≫= λ τj, type_at_exact τj π'
        else None
    end.
End decide.

(** [Desc(R, π) = {π.π_c | π_c ∈ paths(typeAt(τ_R, π))}], with [π] itself
    (def:aenv-core, operation 5). *)
Definition Desc (DD : Decls) (τR : Ty) (π π' : Path) : Prop :=
  ∃ τ πc, TypeAt DD τR π τ ∧ PathOf DD τ πc ∧ π' = π ++ πc.

Section decide.
  Context {DD : Decls}.

  Lemma elem_of_entries_of K e : e ∈ entries_of DD K ↔ e.2.1 = K ∧ e ∈ ctor_entries DD.
  Proof. unfold entries_of. by rewrite elem_of_list_filter. Qed.

  Lemma head_Some_elem {A} (l : list A) x : head l = Some x → x ∈ l.
  Proof. destruct l; simpl; [done|]. intros [= ->]. left. Qed.

  Lemma head_is_Some {A} (l : list A) x : x ∈ l → is_Some (head l).
  Proof. destruct l; simpl; [by intros ?%not_elem_of_nil|by eexists]. Qed.

  (** [TypeOfField] is the decidable [tof_cond], with no hypothesis. *)
  Lemma TypeOfField_iff_cond K j τ' : TypeOfField DD K j τ' ↔ tof_cond DD K j τ'.
  Proof.
    unfold tof_cond. split.
    - intros (τ & τs & Hc & Hu & Hj & Hl).
      assert (Hin : (τ, (K, τs)) ∈ entries_of DD K) by (apply elem_of_entries_of; split; [done|by apply elem_of_ctor_entries]).
      assert (Hall : ∀ e', e' ∈ entries_of DD K → e' = (τ, (K, τs))).
      { intros [τ2 [K2 τs2]] [HK Hin2]%elem_of_entries_of. simpl in HK. subst K2.
        apply elem_of_ctor_entries in Hin2. destruct (Hu _ _ Hin2) as [-> ->]. done. }
      destruct (head (entries_of DD K)) as [e|] eqn:Hh; [|by destruct (head_is_Some _ _ Hin) as [? Hh']; congruence].
      rewrite (Hall e (head_Some_elem _ _ Hh)). split_and!; [|done|done].
      apply Forall_forall. intros e' He'. by apply Hall.
    - destruct (head (entries_of DD K)) as [[τ [K' τs]]|] eqn:Hh; [|done]. intros (Hall & Hj & Hl).
      pose proof (head_Some_elem _ _ Hh) as Hin. apply elem_of_entries_of in Hin as [HK Hin]. simpl in HK. subst K'.
      exists τ, τs. split_and!; [by apply elem_of_ctor_entries| |done|done].
      intros τ2 τs2 Hc2. rewrite Forall_forall in Hall.
      assert (Hin2 : (τ2, (K, τs2)) ∈ entries_of DD K) by (apply elem_of_entries_of; split; [done|by apply elem_of_ctor_entries]).
      apply Hall in Hin2. by injection Hin2 as -> ->.
  Qed.

  #[global] Instance TypeOfField_dec K j τ' : Decision (TypeOfField DD K j τ') :=
    dec_iff (TypeOfField_iff_cond K j τ') _.

  Lemma tof_exact_spec K j τ' : tof_exact DD K j = Some τ' ↔ TypeOfField DD K j τ'.
  Proof.
    rewrite TypeOfField_iff_cond. unfold tof_exact, tof_cond.
    destruct (head (entries_of DD K)) as [e|]; [|done].
    destruct (decide _) as [[Hall Hj]|Hn]; split.
    - intros Hl. done.
    - by intros (_ & _ & ?).
    - done.
    - intros (Hall & Hj & _). exfalso. by apply Hn.
  Qed.

  (** [typeAt], computed exactly with no hypothesis on the declarations. *)
  Lemma type_at_exact_spec τ π τ' : type_at_exact DD τ π = Some τ' ↔ TypeAt DD τ π τ'.
  Proof.
    revert τ. induction π as [|κ π IH]; intros τ; simpl.
    - split; [intros [= <-]; constructor|intros Ht; by apply TypeAt_nil_inv in Ht as ->].
    - split.
      + destruct (decide _) as [Hk|]; [|done].
        destruct (tof_exact DD (kcon κ) (kidx κ)) as [τj|] eqn:Ht; [|done]. simpl. intros H.
        apply tof_exact_spec in Ht. econstructor; [by apply InFac_iff_fac_keys|done|by apply IH].
      + intros (Hf & τj & Htf & Ht)%TypeAt_cons_inv.
        rewrite decide_True by (by apply InFac_iff_fac_keys).
        rewrite (proj2 (tof_exact_spec _ _ _) Htf). simpl. by apply IH.
  Qed.

  #[global] Instance TypeAt_dec τ π τ' : Decision (TypeAt DD τ π τ') :=
    dec_iff (iff_sym (type_at_exact_spec τ π τ')) _.

  Lemma PathOf_iff_exact τ π : PathOf DD τ π ↔ is_Some (type_at_exact DD τ π).
  Proof.
    rewrite PathOf_iff_TypeAt. split.
    - intros [τ' Ht]. exists τ'. by apply type_at_exact_spec.
    - intros [τ' Ht]. exists τ'. by apply type_at_exact_spec.
  Qed.

  (** [π ∈ paths(τ)] is decidable for arbitrary declarations. *)
  #[global] Instance PathOf_dec τ π : Decision (PathOf DD τ π) := dec_iff (PathOf_iff_exact τ π) _.

  Definition desc_cond (τR : Ty) (π π' : Path) : Prop :=
    match type_at_exact DD τR π with
    | Some τ => π `prefix_of` π' ∧ PathOf DD τ (drop (length π) π')
    | None => False
    end.

  #[global] Instance desc_cond_dec τR π π' : Decision (desc_cond τR π π').
  Proof. unfold desc_cond. destruct (type_at_exact DD τR π); apply _. Defined.

  Lemma Desc_iff_cond τR π π' : Desc DD τR π π' ↔ desc_cond τR π π'.
  Proof.
    unfold desc_cond. split.
    - intros (τ & πc & Ht & Hp & ->). rewrite (proj2 (type_at_exact_spec _ _ _) Ht).
      split; [by exists πc|]. by rewrite drop_app_length.
    - destruct (type_at_exact DD τR π) as [τ|] eqn:Ht; [|done]. intros [[πc ->] Hp].
      apply type_at_exact_spec in Ht. rewrite drop_app_length in Hp. by exists τ, πc.
  Qed.

  (** [π' ∈ Desc(R, π)] is decidable for arbitrary declarations. *)
  #[global] Instance Desc_dec τR π π' : Decision (Desc DD τR π π') := dec_iff (Desc_iff_cond τR π π') _.
End decide.
