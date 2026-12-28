(** * Base sorts, datatype declarations and their well-formedness

    Sections "Basic Mathematical Notation and Base Sorts" (def:base-sorts),
    "Datatype and Constructor Declarations" (gr:datadecl) and "Constructor
    Lookup, Field Typing, Factoring, and Datatype Well-Formedness"
    (def:ctors-typeoffield, def:packs, def:wfdecl) of [socal-design.tex].

    Every name sort is its own record over [nat]: distinct types, so that a
    constructor name cannot stand where a datatype name is expected; each has
    decidable equality, a [Countable] instance (finite maps and sets keyed by
    it) and an [Infinite] instance (a name fresh for any finite set exists). *)

From stdpp Require Import prelude gmap.

(** ** Name sorts (def:base-sorts, def:region-location-sorts) *)

(** Data constructor names [K]. *)
Record Con := MkCon { con_id : nat }.
(** Datatype names [τ̃]; a type [τ] is exactly a datatype name (gr:datadecl). *)
Record Ty := MkTy { ty_id : nat }.
(** Term and function variables [x, y, f]. *)
Record Var := MkVar { var_id : nat }.
(** Location atoms [L] (def:region-location-sorts). *)
Record Atom := MkAtom { atom_id : nat }.
(** Region variables [R] (def:region-location-sorts). *)
Record Region := MkRegion { region_id : nat }.

#[global] Instance Con_eq_dec : EqDecision Con.
Proof. solve_decision. Defined.
#[global] Instance Ty_eq_dec : EqDecision Ty.
Proof. solve_decision. Defined.
#[global] Instance Var_eq_dec : EqDecision Var.
Proof. solve_decision. Defined.
#[global] Instance Atom_eq_dec : EqDecision Atom.
Proof. solve_decision. Defined.
#[global] Instance Region_eq_dec : EqDecision Region.
Proof. solve_decision. Defined.

#[global] Instance Con_countable : Countable Con :=
  inj_countable' con_id MkCon (λ x, match x with MkCon _ => eq_refl end).
#[global] Instance Ty_countable : Countable Ty :=
  inj_countable' ty_id MkTy (λ x, match x with MkTy _ => eq_refl end).
#[global] Instance Var_countable : Countable Var :=
  inj_countable' var_id MkVar (λ x, match x with MkVar _ => eq_refl end).
#[global] Instance Atom_countable : Countable Atom :=
  inj_countable' atom_id MkAtom (λ x, match x with MkAtom _ => eq_refl end).
#[global] Instance Region_countable : Countable Region :=
  inj_countable' region_id MkRegion (λ x, match x with MkRegion _ => eq_refl end).

#[global] Instance Con_infinite : Infinite Con :=
  inj_infinite MkCon (Some ∘ con_id) (λ _, eq_refl).
#[global] Instance Ty_infinite : Infinite Ty :=
  inj_infinite MkTy (Some ∘ ty_id) (λ _, eq_refl).
#[global] Instance Var_infinite : Infinite Var :=
  inj_infinite MkVar (Some ∘ var_id) (λ _, eq_refl).
#[global] Instance Atom_infinite : Infinite Atom :=
  inj_infinite MkAtom (Some ∘ atom_id) (λ _, eq_refl).
#[global] Instance Region_infinite : Infinite Region :=
  inj_infinite MkRegion (Some ∘ region_id) (λ _, eq_refl).

(** Finite-name freshness: beside any finite set of names of an infinite sort
    there is a name outside it. Freshness conditions of the document are
    stated against a finite set computed from the configuration; this is the
    fact that makes each of them satisfiable. *)
Lemma exists_fresh_name `{Countable A, Infinite A} (X : gset A) : ∃ x, x ∉ X.
Proof. exists (fresh X). apply is_fresh. Qed.

(** ** Datatype declarations (gr:datadecl) *)

(** [data τ = K₁ τs₁ | … | Kₙ τsₙ]: the constructors are a vector, each with
    its own vector of field types. Field [j] of a constructor is the
    one-based [j]-th entry of its vector, [τs !! (j - 1)]. *)
Record DataDecl := MkDataDecl { dname : Ty; dctors : list (Con * list Ty) }.

(** A program's datatype declarations [dd⃗]. *)
Notation Decls := (list DataDecl).

Section decls.
  Context (DD : Decls).

  (** [(K τs) ∈ Ctors(τ)] (def:ctors-typeoffield): the pairs declared for
      [τ], read off every declaration naming [τ]. *)
  Definition InCtors (τ : Ty) (K : Con) (τs : list Ty) : Prop :=
    ∃ d, d ∈ DD ∧ dname d = τ ∧ (K, τs) ∈ dctors d.

  (** [TypeOfField(K, j) = τ'] (def:ctors-typeoffield): [τ'] is the [j]-th
      field type (one-based) of [K] in [Ctors(τ)], for the unique [τ]
      declaring [K]. A relation that holds only where that [τ] and its field
      vector are unique, so that it is undefined, not many-valued, where the
      document's definite description fails. It is functional unconditionally
      ([TypeOfField_functional]); under name uniqueness it is defined at every
      declared field index ([TypeOfField_exists]). *)
  Definition TypeOfField (K : Con) (j : nat) (τ' : Ty) : Prop :=
    ∃ τ τs, InCtors τ K τs ∧
      (∀ τ2 τs2, InCtors τ2 K τs2 → τ2 = τ ∧ τs2 = τs) ∧
      1 ≤ j ∧ τs !! (j - 1) = Some τ'.

  (** [τ ▷ τ'], [τ] factors to [τ'] (def:packs): some constructor of [τ]
      declares a field of type [τ'] that is not [τ] itself. *)
  Definition Packs (τ τ' : Ty) : Prop :=
    ∃ K τs, InCtors τ K τs ∧ τ' ∈ τs ∧ τ' ≠ τ.

  (** [τ] is declared by [dd⃗]. *)
  Definition Declared (τ : Ty) : Prop := ∃ d, d ∈ DD ∧ dname d = τ.

  (** Item 1 of [⊢data]: each datatype name is declared by at most one
      declaration, and each constructor name appears in exactly one
      declaration, exactly once there: no two constructor entries of [dd⃗],
      in one declaration or in two, share a name. *)
  Definition NamesUnique : Prop :=
    NoDup (dname <$> DD) ∧ NoDup (DD ≫= λ d, fst <$> dctors d).

  (** [⊢data dd⃗] (def:wfdecl), its five items in order. *)
  Record WfDecl : Prop := {
    (** Item 1, name uniqueness. *)
    wf_names_unique : NamesUnique;
    (** Item 2, type completeness: every datatype name appearing as a field
        type is declared. *)
    wf_complete : ∀ d K τs τ', d ∈ DD → (K, τs) ∈ dctors d → τ' ∈ τs → Declared τ';
    (** Item 3, field ordering: within every constructor [K τ'₁ … τ'ₙ] of a
        datatype [τ], for some boundary [m ≤ n], the fields at the one-based
        indices [1..m] are of another datatype (factored) and those at
        [m+1..n] are of [τ] itself (self-recursive). *)
    wf_ordered : ∀ d K τs, d ∈ DD → (K, τs) ∈ dctors d →
      ∃ m, m ≤ length τs ∧
        (∀ j τj, 1 ≤ j → j ≤ m → τs !! (j - 1) = Some τj → τj ≠ dname d) ∧
        (∀ j τj, m + 1 ≤ j → τs !! (j - 1) = Some τj → τj = dname d);
    (** Item 4, acyclicity: [▷] is acyclic, i.e. its transitive closure is
        irreflexive. *)
    wf_acyclic : ∀ τ, ¬ tc Packs τ τ;
    (** Item 5, inhabitation: every declaration declares a constructor. *)
    wf_inhabited : ∀ d, d ∈ DD → dctors d ≠ [];
  }.
End decls.

(** Constructor membership is decidable over the finite declarations. *)
#[global] Instance InCtors_dec DD τ K τs : Decision (InCtors DD τ K τs).
Proof.
  unfold InCtors.
  destruct (decide (Exists (λ d, dname d = τ ∧ (K, τs) ∈ dctors d) DD)) as [H|H].
  - left. apply Exists_exists in H as (d & ? & ? & ?). eauto.
  - right. intros (d & ? & ? & ?). apply H, Exists_exists. eauto.
Defined.

(** A type is declared iff it is among the declared names. *)
Lemma Declared_iff_names DD τ : Declared DD τ ↔ τ ∈ dname <$> DD.
Proof.
  rewrite elem_of_list_fmap. split.
  - intros (d & Hd & <-). by exists d.
  - intros (d & -> & Hd). by exists d.
Qed.

#[global] Instance Declared_dec DD τ : Decision (Declared DD τ).
Proof.
  destruct (decide (τ ∈ dname <$> DD)) as [H|H]; [left|right]; by rewrite Declared_iff_names.
Defined.

(** ** Facts about constructor and field lookup *)

(** Two members of a list with the same image under [f] are equal when the
    image list has no duplicates. *)
Lemma NoDup_fmap_inj_on {A B} (f : A → B) (l : list A) x y :
  NoDup (f <$> l) → x ∈ l → y ∈ l → f x = f y → x = y.
Proof.
  induction l as [|a l IH]; simpl; intros Hnd Hx Hy Hf.
  - by apply not_elem_of_nil in Hx.
  - apply NoDup_cons in Hnd as [Hna Hnd].
    apply elem_of_cons in Hx as [->|Hx]; apply elem_of_cons in Hy as [->|Hy]; auto.
    + exfalso. apply Hna. rewrite Hf. by apply elem_of_list_fmap_1.
    + exfalso. apply Hna. rewrite <-Hf. by apply elem_of_list_fmap_1.
Qed.

(** The constructor entries of [dd⃗], each with its declaring datatype. *)
Definition ctor_entries (DD : Decls) : list (Ty * (Con * list Ty)) :=
  DD ≫= λ d, pair (dname d) <$> dctors d.

Lemma ctor_entries_names DD :
  (fst ∘ snd) <$> ctor_entries DD = DD ≫= λ d, fst <$> dctors d.
Proof.
  unfold ctor_entries. induction DD as [|d DD IH]; [done|].
  rewrite !bind_cons, fmap_app, IH, <-list_fmap_compose. done.
Qed.

Lemma elem_of_ctor_entries DD τ K τs :
  (τ, (K, τs)) ∈ ctor_entries DD ↔ InCtors DD τ K τs.
Proof.
  unfold ctor_entries, InCtors. rewrite elem_of_list_bind. split.
  - intros (d & Hin & Hd). apply elem_of_list_fmap in Hin as (e & [= -> <-] & He).
    eauto.
  - intros (d & Hd & <- & He). exists d. split; [|done].
    apply elem_of_list_fmap. eauto.
Qed.

Section lookup.
  Context {DD : Decls}.

  (** Under name uniqueness (item 1 of [⊢data]) a constructor name alone
      determines its datatype and its field vector. *)
  Lemma InCtors_unique τ1 τ2 K τs1 τs2 :
    NamesUnique DD → InCtors DD τ1 K τs1 → InCtors DD τ2 K τs2 → τ1 = τ2 ∧ τs1 = τs2.
  Proof.
    intros [_ Hnd] H1 H2. rewrite <-ctor_entries_names in Hnd.
    apply elem_of_ctor_entries in H1, H2.
    pose proof (NoDup_fmap_inj_on _ _ _ _ Hnd H1 H2 eq_refl) as [= -> ->]. done.
  Qed.

  (** [TypeOfField] is a partial function: its definition asks the declaring
      type to be unique, so it never answers two field types. *)
  Lemma TypeOfField_functional K j τ1 τ2 :
    TypeOfField DD K j τ1 → TypeOfField DD K j τ2 → τ1 = τ2.
  Proof.
    intros (τ & τs & Hc & Hu & _ & Hl) (τ' & τs' & Hc' & _ & _ & Hl').
    destruct (Hu _ _ Hc') as [_ ->]. congruence.
  Qed.

  (** [TypeOfField] read off any declaring entry, under name uniqueness. *)
  Lemma TypeOfField_of_InCtors τ K τs j τ' :
    NamesUnique DD → InCtors DD τ K τs → 1 ≤ j → τs !! (j - 1) = Some τ' →
    TypeOfField DD K j τ'.
  Proof.
    intros Hnu Hc Hj Hl. exists τ, τs. split_and!; [done| |done|done].
    intros τ2 τs2 Hc2. destruct (InCtors_unique _ _ _ _ _ Hnu Hc2 Hc). done.
  Qed.

  (** Existence at valid declared field indices: under name uniqueness,
      [TypeOfField(K, j)] is defined at every declared constructor [K] and
      every [1 ≤ j ≤] the arity of [K], and is its [j]-th field type. *)
  Lemma TypeOfField_exists τ K τs j :
    NamesUnique DD → InCtors DD τ K τs → 1 ≤ j → j ≤ length τs →
    ∃ τ', TypeOfField DD K j τ' ∧ τs !! (j - 1) = Some τ'.
  Proof.
    intros Hnu Hc Hj Hlen.
    destruct (lookup_lt_is_Some_2 τs (j - 1)) as [τ' Hl]; [lia|].
    exists τ'. split; [|done]. by eapply TypeOfField_of_InCtors.
  Qed.

  (** Where defined, [TypeOfField(K, j)] is the [j]-th entry of the vector
      every declaring entry of [K] carries. *)
  Lemma TypeOfField_inv τ K τs j τ' :
    TypeOfField DD K j τ' → InCtors DD τ K τs → 1 ≤ j ∧ τs !! (j - 1) = Some τ'.
  Proof.
    intros (τ0 & τs0 & _ & Hu & Hj & Hl) Hc. destruct (Hu _ _ Hc) as [_ ->]. done.
  Qed.

  (** Invalid field indices are rejected: index [0] (field indices are
      one-based) and any index past the arity of a declared constructor. *)
  Lemma TypeOfField_index_invalid τ K τs j τ' :
    InCtors DD τ K τs → (j = 0 ∨ length τs < j) → ¬ TypeOfField DD K j τ'.
  Proof.
    intros Hc Hj Htf. destruct (TypeOfField_inv _ _ _ _ _ Htf Hc) as [Hj1 Hl].
    apply lookup_lt_Some in Hl. lia.
  Qed.

  (** An undeclared constructor has no field types. *)
  Lemma TypeOfField_undeclared K j τ' :
    (∀ τ τs, ¬ InCtors DD τ K τs) → ¬ TypeOfField DD K j τ'.
  Proof. intros Hn (τ & τs & Hc & _). by eapply Hn. Qed.

  (** Under [⊢data], every field type is a declared type (item 2 with
      item 1, as def:wfdecl says). *)
  Lemma TypeOfField_declared K j τ' :
    WfDecl DD → TypeOfField DD K j τ' → Declared DD τ'.
  Proof.
    intros Hwf (τ & τs & (d & Hd & _ & He) & _ & _ & Hl).
    eapply wf_complete; [done|done|done|]. by eapply elem_of_list_lookup_2.
  Qed.

  (** A sufficient condition for item 4: a rank on datatype names that
      every [▷]-edge strictly decreases. *)
  Lemma Packs_acyclic_of_rank (rank : Ty → nat) :
    (∀ τ τ', Packs DD τ τ' → rank τ' < rank τ) → ∀ τ, ¬ tc (Packs DD) τ τ.
  Proof.
    intros Hrank τ Htc.
    assert (Hlt : ∀ x y, tc (Packs DD) x y → rank y < rank x).
    { induction 1 as [x y Hxy|x y z Hxy _ IH]; [by apply Hrank|].
      specialize (Hrank _ _ Hxy). lia. }
    specialize (Hlt _ _ Htc). lia.
  Qed.

  (** Under [⊢data], [Ctors(τ)] is non-empty at every declared [τ]
      (item 5). *)
  Lemma Ctors_nonempty τ : WfDecl DD → Declared DD τ → ∃ K τs, InCtors DD τ K τs.
  Proof.
    intros Hwf (d & Hd & <-). destruct (dctors d) as [|[K τs] cs] eqn:Hcs.
    - by destruct (wf_inhabited _ Hwf d Hd).
    - exists K, τs, d. rewrite Hcs. split_and!; [done|done|]. left.
  Qed.
End lookup.
