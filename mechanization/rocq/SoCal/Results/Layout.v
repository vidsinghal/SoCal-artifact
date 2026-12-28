(** * Well-founded factoring, paths, the zero cursor, and adequacy

    Closes the deferred obligations D1–D3 (CORRESPONDENCE.md, D1–D3:
    well-founded factoring, paths, and the zero cursor):
    - D3: under [⊢data] (acyclicity of [▷] and the finiteness of the
      declarations) recursion from a datatype into the field types of its
      factored positions is well founded ([Packs_wf]), and the inductive
      predicates [PathOf], [TypeAt], [IsCursor] and [IsZeroCursor] are the
      unique solutions of their defining equations;
    - D1: every path of a type is no longer than [length DD]
      ([PathOf_length_bound]), and [paths_of] enumerates [paths(τ)] exactly
      ([paths_of_spec]);
    - D2: [zero_cursor DD τ] is [zeroCursor(τ)] at every type
      ([zero_cursor_spec]) and satisfies def:zerocursor's equation
      ([zero_cursor_eqn]).

    Orientation. [Packs DD parent child] reads "[parent ▷ child]": [child] is
    the field type of a factored position of [parent]. The recursion of
    def:pathsof, gr:concrete-locations and def:zerocursor goes from [parent]
    to [child], so the relation that must be well founded is
    [λ child parent, Packs DD parent child] ([PacksChild]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Results.Cursor.

(** The relation recursion descends along: [PacksChild DD child parent] iff
    [parent ▷ child]. *)
Definition PacksChild (DD : Decls) (child parent : Ty) : Prop := Packs DD parent child.

Section layout.
  Context {DD : Decls}.

  (** ** Factored positions, computed *)

  Lemma elem_of_fac_keys τ κ τj :
    (κ, τj) ∈ fac_keys DD τ ↔
    ∃ τs, InCtors DD τ (kcon κ) τs ∧ 1 ≤ kidx κ ∧ τs !! (kidx κ - 1) = Some τj ∧ τj ≠ τ.
  Proof.
    unfold fac_keys. rewrite elem_of_list_bind. split.
    - intros (d & Hin & Hd). destruct (decide (dname d = τ)) as [<-|]; [|by apply not_elem_of_nil in Hin].
      apply elem_of_list_bind in Hin as ([K τs] & Hin & Hc). simpl in Hin.
      apply elem_of_list_omap in Hin as ([j τj'] & Hjt & Hsome). simpl in Hsome.
      destruct (decide (τj' = dname d)); [done|]. injection Hsome as <- <-.
      apply elem_of_list_lookup in Hjt as [ix Hix]. rewrite list_lookup_imap in Hix.
      destruct (τs !! ix) eqn:Hl; simplify_eq/=.
      exists τs. split_and!; simpl; [by exists d|lia|by rewrite ?Nat.sub_0_r|done].
    - destruct κ as [K j]; simpl. intros (τs & (d & Hd & <- & Hc) & Hj & Hl & Hne).
      exists d. split; [|done]. rewrite decide_True by done.
      apply elem_of_list_bind. exists (K, τs). split; [|done]. simpl.
      apply elem_of_list_omap. exists (j - 1, τj). split.
      + apply elem_of_list_lookup. exists (j - 1). by rewrite list_lookup_imap, Hl.
      + simpl. rewrite decide_False by done. do 3 f_equal. lia.
  Qed.

  (** [κ ∈ Fac(τ)] iff [κ] is a key of [fac_keys DD τ]. *)
  Lemma InFac_iff_fac_keys τ κ : InFac DD τ κ ↔ κ ∈ (fac_keys DD τ).*1.
  Proof.
    rewrite elem_of_list_fmap. split.
    - intros (τs & τj & Hc & Hj & Hl & Hne). exists (κ, τj). split; [done|].
      apply elem_of_fac_keys. eauto.
    - intros ([κ' τj] & -> & Hin). apply elem_of_fac_keys in Hin as (τs & ?). by exists τs, τj.
  Qed.

  (** Under name uniqueness, [fac_keys] lists exactly the factored positions
      with their field types. *)
  Lemma fac_keys_spec τ κ τj :
    NamesUnique DD →
    (κ, τj) ∈ fac_keys DD τ ↔ InFac DD τ κ ∧ TypeOfField DD (kcon κ) (kidx κ) τj.
  Proof.
    intros Hnu. rewrite elem_of_fac_keys. split.
    - intros (τs & Hc & Hj & Hl & Hne). split; [by exists τs, τj|].
      by eapply TypeOfField_of_InCtors.
    - intros [(τs & τj' & Hc & Hj & Hl & Hne) Htf].
      destruct (TypeOfField_inv _ _ _ _ _ Htf Hc) as [_ Hl']. rewrite Hl in Hl'.
      injection Hl' as <-. eauto.
  Qed.

  (** ** Field lookup, computed *)

  Lemma head_filter_Some {A} (P : A → Prop) `{∀ x, Decision (P x)} (l : list A) x :
    head (filter P l) = Some x → x ∈ l ∧ P x.
  Proof.
    induction l as [|y l IH]; simpl; [done|]. rewrite filter_cons.
    destruct (decide (P y)); simpl.
    - intros [= <-]. split; [left|done].
    - intros Hx. destruct (IH Hx). split; [by right|done].
  Qed.

  Lemma head_filter_is_Some {A} (P : A → Prop) `{∀ x, Decision (P x)} (l : list A) x :
    x ∈ l → P x → is_Some (head (filter P l)).
  Proof.
    induction l as [|y l IH]; simpl; [by intros ?%not_elem_of_nil|].
    rewrite filter_cons. intros Hx HP. destruct (decide (P y)); [by eexists|].
    apply elem_of_cons in Hx as [->|Hx]; [done|]. by apply IH.
  Qed.

  Lemma ctor_lookup_Some K τ τs : ctor_lookup DD K = Some (τ, τs) → InCtors DD τ K τs.
  Proof.
    unfold ctor_lookup. destruct (head _) as [[τ' [K' τs']]|] eqn:Hh; [|done].
    simpl. intros [= <- <-]. apply head_filter_Some in Hh as [Hin HK]. simpl in HK; subst.
    by apply elem_of_ctor_entries.
  Qed.

  Lemma ctor_lookup_is_Some K τ τs : InCtors DD τ K τs → is_Some (ctor_lookup DD K).
  Proof.
    intros Hc. apply elem_of_ctor_entries in Hc. unfold ctor_lookup.
    destruct (head_filter_is_Some (λ e : Ty * (Con * list Ty), e.2.1 = K) _ _ Hc eq_refl) as [x ->].
    by eexists.
  Qed.

  (** The computed field type agrees with [TypeOfField] wherever the latter
      is defined, with no hypothesis... *)
  Lemma type_of_field_complete K j τ' :
    TypeOfField DD K j τ' → type_of_field DD K j = Some τ'.
  Proof.
    intros Htf. pose proof Htf as (τ & τs & Hc & Hu & Hj & Hl).
    unfold type_of_field. rewrite decide_False by lia.
    destruct (ctor_lookup_is_Some _ _ _ Hc) as [[τ0 τs0] Hlk]. rewrite Hlk. simpl.
    apply ctor_lookup_Some in Hlk. by destruct (TypeOfField_inv _ _ _ _ _ Htf Hlk).
  Qed.

  (** ... and is [TypeOfField] exactly under name uniqueness. *)
  Lemma type_of_field_spec K j τ' :
    NamesUnique DD → type_of_field DD K j = Some τ' ↔ TypeOfField DD K j τ'.
  Proof.
    intros Hnu. split; [|apply type_of_field_complete].
    unfold type_of_field. destruct (decide (j = 0)); [done|].
    destruct (ctor_lookup DD K) as [[τ τs]|] eqn:Hlk; [|done]. simpl. intros Hl.
    apply ctor_lookup_Some in Hlk. eapply TypeOfField_of_InCtors; eauto. lia.
  Qed.

  (** ** [typeAt], computed by recursion on the path *)

  Lemma type_at_complete τ π τ' : TypeAt DD τ π τ' → type_at DD τ π = Some τ'.
  Proof.
    induction 1 as [τ|τ τj τ' κ π Hf Htf _ IH]; simpl; [done|].
    rewrite decide_True by (by apply InFac_iff_fac_keys).
    by rewrite (type_of_field_complete _ _ _ Htf).
  Qed.

  Lemma type_at_spec τ π τ' : NamesUnique DD → type_at DD τ π = Some τ' ↔ TypeAt DD τ π τ'.
  Proof.
    intros Hnu. split; [|apply type_at_complete].
    revert τ. induction π as [|κ π IH]; intros τ; simpl.
    - intros [= <-]. constructor.
    - destruct (decide _) as [Hk|]; [|done].
      destruct (type_of_field DD (kcon κ) (kidx κ)) as [τj|] eqn:Htf; [|done]. simpl. intros Ht.
      apply type_of_field_spec in Htf; [|done].
      econstructor; [by apply InFac_iff_fac_keys|done|by apply IH].
  Qed.

  Lemma PathOf_iff_type_at τ π : NamesUnique DD → PathOf DD τ π ↔ is_Some (type_at DD τ π).
  Proof.
    intros Hnu. rewrite PathOf_iff_TypeAt. split.
    - intros [τ' Ht]. exists τ'. by apply type_at_complete.
    - intros [τ' Ht]. exists τ'. by apply type_at_spec.
  Qed.
End layout.

Section paths.
  Context {DD : Decls}.

  (** ** Recursion on the finite path: [paths(τ)] and [typeAt] *)

  (** The defining equation of def:pathsof, as a functional on predicates:
      [paths(τ) = {ε} ∪ {κ.π | κ ∈ Fac(τ), π ∈ paths(TypeOfField κ)}]. *)
  Definition PathsStep (Q : Ty → Path → Prop) (τ : Ty) (π : Path) : Prop :=
    π = [] ∨ ∃ κ π' τj, π = κ :: π' ∧ InFac DD τ κ ∧ TypeOfField DD (kcon κ) (kidx κ) τj ∧ Q τj π'.

  (** The defining equation of def:typeat, both clauses with the second's
      side condition. *)
  Definition TypeAtStep (Q : Ty → Path → Ty → Prop) (τ : Ty) (π : Path) (τ' : Ty) : Prop :=
    (π = [] ∧ τ' = τ) ∨
    ∃ κ π' τj, π = κ :: π' ∧ InFac DD τ κ ∧ TypeOfField DD (kcon κ) (kidx κ) τj ∧ Q τj π' τ'.

  (** [PathOf] satisfies its defining equation... *)
  Lemma PathOf_unfold τ π : PathOf DD τ π ↔ PathsStep (PathOf DD) τ π.
  Proof.
    split.
    - destruct 1 as [|τ τj κ π Hf Htf Hp]; [by left|right]. eauto 10.
    - intros [->|(κ & π' & τj & -> & Hf & Htf & Hp)]; econstructor; eauto.
  Qed.

  (** ... and is its only solution, pointwise. The recursion is on the
      path, so no hypothesis on the declarations is needed. *)
  Theorem PathOf_unique_solution (Q : Ty → Path → Prop) :
    (∀ τ π, Q τ π ↔ PathsStep Q τ π) → ∀ τ π, Q τ π ↔ PathOf DD τ π.
  Proof.
    intros HQ τ π. revert τ. induction π as [|κ π IH]; intros τ.
    - rewrite HQ. split; [constructor|by left].
    - rewrite HQ, PathOf_unfold. unfold PathsStep. split.
      + intros [?|(κ' & π' & τj & [= <- <-] & Hf & Htf & Hq)]; [done|].
        right. exists κ, π, τj. split_and!; [done|done|done|]. by apply IH.
      + intros [?|(κ' & π' & τj & [= <- <-] & Hf & Htf & Hq)]; [done|].
        right. exists κ, π, τj. split_and!; [done|done|done|]. by apply IH.
  Qed.

  Lemma TypeAt_unfold τ π τ' : TypeAt DD τ π τ' ↔ TypeAtStep (TypeAt DD) τ π τ'.
  Proof.
    split.
    - destruct 1 as [|τ τj τ' κ π Hf Htf Ht]; [by left|right]. eauto 10.
    - intros [[-> ->]|(κ & π' & τj & -> & Hf & Htf & Ht)]; econstructor; eauto.
  Qed.

  Theorem TypeAt_unique_solution (Q : Ty → Path → Ty → Prop) :
    (∀ τ π τ', Q τ π τ' ↔ TypeAtStep Q τ π τ') → ∀ τ π τ', Q τ π τ' ↔ TypeAt DD τ π τ'.
  Proof.
    intros HQ τ π. revert τ. induction π as [|κ π IH]; intros τ τ'.
    - rewrite HQ, TypeAt_unfold. unfold TypeAtStep. split.
      + intros [?|(? & ? & ? & ? & _)]; [by left|done].
      + intros [?|(? & ? & ? & ? & _)]; [by left|done].
    - rewrite HQ, TypeAt_unfold. unfold TypeAtStep. split.
      + intros [[? _]|(κ' & π' & τj & [= <- <-] & Hf & Htf & Hq)]; [done|].
        right. exists κ, π, τj. split_and!; [done|done|done|]. by apply IH.
      + intros [[? _]|(κ' & π' & τj & [= <- <-] & Hf & Htf & Hq)]; [done|].
        right. exists κ, π, τj. split_and!; [done|done|done|]. by apply IH.
  Qed.

  (** ** D3: well-founded recursion through factoring *)

  (** A [▷]-parent is a declared type. *)
  Lemma Packs_parent_declared τ τ' : Packs DD τ τ' → τ ∈ dname <$> DD.
  Proof.
    intros (K & τs & (d & Hd & <- & _) & _). apply elem_of_list_fmap. by exists d.
  Qed.

  Local Lemma NoDup_length_le (l k : list Ty) : NoDup l → (∀ x, x ∈ l → x ∈ k) → length l ≤ length k.
  Proof. intros. by apply submseteq_length, NoDup_submseteq. Qed.

  (** The core of D3: along any [▷]-chain the types are distinct and
      declared, so a chain that has visited the types [V] (each of which
      reaches the current type) has at most [length DD - length V] further
      steps. [Acc] is proved by induction on that remaining budget. *)
  Local Lemma Packs_acc_budget :
    (∀ τ, ¬ tc (Packs DD) τ τ) →
    ∀ k V τ, NoDup V → (∀ x, x ∈ V → x ∈ dname <$> DD) → (∀ x, x ∈ V → tc (Packs DD) x τ) →
      length (dname <$> DD) - length V ≤ k → Acc (PacksChild DD) τ.
  Proof.
    intros Hacyc k. induction k as [|k IH]; intros V τ Hnd Hdecl Hreach Hk;
      constructor; intros τ' Hp; unfold PacksChild in Hp.
    - exfalso.
      assert (Hτ : τ ∉ V) by (intros Hin; by apply (Hacyc τ), Hreach).
      assert (length (τ :: V) ≤ length (dname <$> DD)).
      { apply NoDup_length_le; [by constructor|].
        intros x [->|Hx]%elem_of_cons; [by eapply Packs_parent_declared|by apply Hdecl]. }
      simpl in *. lia.
    - assert (Hτ : τ ∉ V) by (intros Hin; by apply (Hacyc τ), Hreach).
      assert (Hlen : length (τ :: V) ≤ length (dname <$> DD)).
      { apply NoDup_length_le; [by constructor|].
        intros x [->|Hx]%elem_of_cons; [by eapply Packs_parent_declared|by apply Hdecl]. }
      apply (IH (τ :: V)).
      + by constructor.
      + intros x [->|Hx]%elem_of_cons; [by eapply Packs_parent_declared|by apply Hdecl].
      + intros x [->|Hx]%elem_of_cons; [by apply tc_once|]. eapply tc_r; [by apply Hreach|done].
      + simpl in *. lia.
  Qed.

  (** D3. Recursion from a datatype into the field types of its factored
      positions is well founded, from acyclicity (item 4 of [⊢data]) and the
      finiteness of the declarations alone; no rank on types is assumed. *)
  Theorem Packs_wf : (∀ τ, ¬ tc (Packs DD) τ τ) → well_founded (PacksChild DD).
  Proof.
    intros Hacyc τ. apply (Packs_acc_budget Hacyc (length (dname <$> DD)) []).
    - constructor.
    - by intros ? ?%not_elem_of_nil.
    - by intros ? ?%not_elem_of_nil.
    - simpl. lia.
  Qed.

  Corollary WfDecl_Packs_wf : WfDecl DD → well_founded (PacksChild DD).
  Proof. intros Hwf. apply Packs_wf, wf_acyclic, Hwf. Qed.

  (** ** D1: paths are bounded, and enumerated exactly *)

  Local Lemma PathOf_length_budget :
    (∀ τ, ¬ tc (Packs DD) τ τ) →
    ∀ τ π, PathOf DD τ π →
    ∀ V, NoDup V → (∀ x, x ∈ V → x ∈ dname <$> DD) → (∀ x, x ∈ V → tc (Packs DD) x τ) →
      length π + length V ≤ length (dname <$> DD).
  Proof.
    intros Hacyc τ π Hp. induction Hp as [τ|τ τj κ π Hf Htf Hp IH]; intros V Hnd Hdecl Hreach.
    - simpl. by apply NoDup_length_le.
    - assert (Hpk : Packs DD τ τj) by (by eapply InFac_Packs).
      assert (Hτ : τ ∉ V) by (intros Hin; by apply (Hacyc τ), Hreach).
      specialize (IH (τ :: V)). simpl in *. enough (length π + S (length V) ≤ length (dname <$> DD)) by lia.
      apply IH.
      + by constructor.
      + intros x [->|Hx]%elem_of_cons; [by eapply Packs_parent_declared|by apply Hdecl].
      + intros x [->|Hx]%elem_of_cons; [by apply tc_once|]. eapply tc_r; [by apply Hreach|done].
  Qed.

  (** D1 (bound). Under acyclicity every path of every type has length at
      most [length DD], the number of declarations. *)
  Theorem PathOf_length_bound τ π :
    (∀ τ, ¬ tc (Packs DD) τ τ) → PathOf DD τ π → length π ≤ length DD.
  Proof.
    intros Hacyc Hp. rewrite <-(length_fmap dname DD).
    pose proof (PathOf_length_budget Hacyc τ π Hp [] ltac:(constructor) ltac:(by intros ? ?%not_elem_of_nil) ltac:(by intros ? ?%not_elem_of_nil)).
    simpl in *. lia.
  Qed.

  (** [paths_fuel f τ] lists exactly the paths of [τ] of length at most [f]. *)
  Lemma paths_fuel_spec f τ π :
    NamesUnique DD → π ∈ paths_fuel DD f τ ↔ PathOf DD τ π ∧ length π ≤ f.
  Proof.
    intros Hnu. revert τ π. induction f as [|f IH]; intros τ π; simpl.
    - rewrite elem_of_list_singleton. split; [intros ->; split; [constructor|simpl; lia]|].
      intros [_ ?]. destruct π; [done|simpl in *; lia].
    - rewrite elem_of_cons, elem_of_list_bind. split.
      + intros [->|([κ τj] & Hin & Hkt)]; [split; [constructor|simpl; lia]|].
        apply elem_of_list_fmap in Hin as (π' & -> & Hin). apply IH in Hin as [Hp Hl].
        apply fac_keys_spec in Hkt as [Hf Htf]; [|done].
        split; [econstructor; eauto|simpl; lia].
      + intros [Hp Hl]. destruct Hp as [τ|τ τj κ π Hf Htf Hp]; [by left|right].
        exists (κ, τj). split; [|by apply fac_keys_spec].
        apply elem_of_list_fmap. exists π. split; [done|]. apply IH. simpl in Hl. split; [done|lia].
  Qed.

  (** D1 (enumeration). Under [⊢data], [paths_of DD τ] lists exactly
      [paths(τ)]. *)
  Theorem paths_of_spec τ π : WfDecl DD → π ∈ paths_of DD τ ↔ PathOf DD τ π.
  Proof.
    intros Hwf. unfold paths_of. rewrite paths_fuel_spec by apply Hwf. split; [by intros []|].
    intros Hp. split; [done|]. eapply PathOf_length_bound; [apply Hwf|done].
  Qed.

  (** [paths(τ)] is finite, as def:pathsof states. *)
  Corollary paths_finite τ : WfDecl DD → ∃ l : list Path, ∀ π, π ∈ l ↔ PathOf DD τ π.
  Proof. intros Hwf. exists (paths_of DD τ). intros π. by apply paths_of_spec. Qed.
End paths.

Section cursors.
  Context {DD : Decls}.

  (** The field type the formation predicates name at a key: the computed
      [TypeOfField], defaulting to [τ] where it is undefined (a key with no
      entry). *)
  Definition fty_of (τ : Ty) (κ : Key) : Ty :=
    from_option id τ (type_of_field DD (kcon κ) (kidx κ)).

  Lemma fty_of_TypeOfField τ κ τj : TypeOfField DD (kcon κ) (kidx κ) τj → fty_of τ κ = τj.
  Proof. intros Htf. unfold fty_of. by rewrite (type_of_field_complete _ _ _ Htf). Qed.

  (** ** Recursion through factoring: the formation of layout cursors *)

  (** The defining equation of gr:concrete-locations, as a functional on
      predicates: one entry at each [κ ∈ Fac(τ)] and no other key, each in
      the predicate at [TypeOfField κ]. *)
  Definition CursorStep (Q : Ty → cursor → Prop) (τ : Ty) (c : cursor) : Prop :=
    (∀ κ, is_Some (cur_sub c !! κ) ↔ InFac DD τ κ) ∧
    ∀ κ c', cur_sub c !! κ = Some c' →
      ∃ τj, TypeOfField DD (kcon κ) (kidx κ) τj ∧ Q τj c'.

  (** The defining equation of def:zerocursor: root index [0], and the same
      entries as a cursor, each a zero cursor. *)
  Definition ZeroStep (Q : Ty → cursor → Prop) (τ : Ty) (c : cursor) : Prop :=
    cur_idx c = 0 ∧ CursorStep Q τ c.

  (** [IsCursor] satisfies its defining equation (no hypothesis). *)
  Lemma IsCursor_unfold τ c : IsCursor DD τ c ↔ CursorStep (IsCursor DD) τ c.
  Proof.
    split.
    - intros Hc. inversion Hc as [τ' i s fty Hdom Hty Hsub]; subst; simpl.
      split; [done|]. intros κ c' Hc'. exists (fty κ). split; [by eapply Hty|by eapply Hsub].
    - destruct c as [i s]; simpl. intros [Hdom Hsub].
      apply (IsCursor_mk _ _ _ _ (fty_of τ)); [done| |].
      + intros κ c' Hc'. destruct (Hsub _ _ Hc') as (τj & Htf & _).
        by rewrite (fty_of_TypeOfField _ _ _ Htf).
      + intros κ c' Hc'. destruct (Hsub _ _ Hc') as (τj & Htf & Hq).
        by rewrite (fty_of_TypeOfField _ _ _ Htf).
  Qed.

  Lemma IsZeroCursor_unfold τ c : IsZeroCursor DD τ c ↔ ZeroStep (IsZeroCursor DD) τ c.
  Proof.
    split.
    - intros Hz. inversion Hz as [τ' s fty Hdom Hty Hsub]; subst.
      unfold ZeroStep, CursorStep; simpl. split_and!; [done|exact Hdom|]. intros κ c' Hc'. exists (fty κ). split; [by eapply Hty|by eapply Hsub].
    - destruct c as [i s]. unfold ZeroStep, CursorStep; simpl. intros (-> & Hdom & Hsub).
      apply (IsZeroCursor_mk _ _ _ (fty_of τ)); [done| |].
      + intros κ c' Hc'. destruct (Hsub _ _ Hc') as (τj & Htf & _).
        by rewrite (fty_of_TypeOfField _ _ _ Htf).
      + intros κ c' Hc'. destruct (Hsub _ _ Hc') as (τj & Htf & Hq).
        by rewrite (fty_of_TypeOfField _ _ _ Htf).
  Qed.

  (** Under the well-foundedness of D3, [IsCursor] is the only solution of
      its equation, pointwise, for arbitrary cursors: any predicate that
      satisfies gr:concrete-locations' recursion agrees with it on every type
      and every cursor. The induction is on the type, along [PacksChild]. *)
  Theorem IsCursor_unique_solution (Q : Ty → cursor → Prop) :
    well_founded (PacksChild DD) →
    (∀ τ c, Q τ c ↔ CursorStep Q τ c) → ∀ τ c, Q τ c ↔ IsCursor DD τ c.
  Proof.
    intros Hwf HQ τ. induction (Hwf τ) as [τ _ IH]. intros c.
    rewrite HQ, IsCursor_unfold. unfold CursorStep.
    split; intros [Hdom Hsub]; (split; [done|]); intros κ c' Hc';
      destruct (Hsub _ _ Hc') as (τj & Htf & Hq); exists τj; (split; [done|]);
      assert (Hf : InFac DD τ κ) by (apply Hdom; by eexists);
      (apply (IH τj); [by eapply InFac_Packs|done]).
  Qed.

  Theorem IsZeroCursor_unique_solution (Q : Ty → cursor → Prop) :
    well_founded (PacksChild DD) →
    (∀ τ c, Q τ c ↔ ZeroStep Q τ c) → ∀ τ c, Q τ c ↔ IsZeroCursor DD τ c.
  Proof.
    intros Hwf HQ τ. induction (Hwf τ) as [τ _ IH]. intros c.
    rewrite HQ, IsZeroCursor_unfold. unfold ZeroStep, CursorStep.
    split; intros (Hi & Hdom & Hsub); (split_and!; [done|done|]); intros κ c' Hc';
      destruct (Hsub _ _ Hc') as (τj & Htf & Hq); exists τj; (split; [done|]);
      assert (Hf : InFac DD τ κ) by (apply Hdom; by eexists);
      (apply (IH τj); [by eapply InFac_Packs|done]).
  Qed.

  (** ** The recursive interpretation, literally *)

  (** One step of gr:concrete-locations' recursion, consulting the
      recursive predicate only at [▷]-children of [τ] (the proof [p] of
      [PacksChild τj τ] is what licenses the recursive call). *)
  Definition layout_step (τ : Ty) (rec : ∀ τj, PacksChild DD τj τ → cursor → Prop)
      (c : cursor) : Prop :=
    (∀ κ, is_Some (cur_sub c !! κ) ↔ InFac DD τ κ) ∧
    ∀ κ c', cur_sub c !! κ = Some c' →
      ∃ τj (p : PacksChild DD τj τ), TypeOfField DD (kcon κ) (kidx κ) τj ∧ rec τj p c'.

  (** [LayoutCursor(τ)] defined by well-founded recursion on [τ] along
      [PacksChild] (std's [Fix]), as the document defines it: this is the
      recursive interpretation, for any proof of well-foundedness. *)
  Definition LayoutCursorRec (hwf : well_founded (PacksChild DD)) : Ty → cursor → Prop :=
    Fix hwf (λ _, cursor → Prop) layout_step.

  (** The recursive interpretation and the inductive predicate agree on every
      type and every cursor. The proof unfolds [Fix] one step at a time
      ([Fix_F_eq], which holds by computation) and inducts on the
      accessibility proof, so it needs neither function nor propositional
      extensionality: it states pointwise equivalence, never equality of
      predicate functions. *)
  Theorem LayoutCursorRec_iff (hwf : well_founded (PacksChild DD)) τ c :
    LayoutCursorRec hwf τ c ↔ IsCursor DD τ c.
  Proof.
    unfold LayoutCursorRec, Fix. generalize (hwf τ) as a. revert c.
    induction (hwf τ) as [τ _ IH]. intros c a.
    rewrite <-(Fix_F_eq _ layout_step a). rewrite IsCursor_unfold. unfold layout_step, CursorStep.
    split; intros [Hdom Hsub]; (split; [done|]); intros κ c' Hc'.
    - destruct (Hsub _ _ Hc') as (τj & p & Htf & Hr). exists τj. split; [done|].
      by apply (IH τj p c' (Acc_inv a p)).
    - destruct (Hsub _ _ Hc') as (τj & Htf & Hq).
      assert (p : PacksChild DD τj τ).
      { eapply InFac_Packs; [apply Hdom; by eexists|done]. }
      exists τj, p. split; [done|]. by apply (IH τj p c' (Acc_inv a p)).
  Qed.

  (** ** D2: the zero cursor exists, is computed, and satisfies its equation *)

  Lemma zero_fuel_spec f τ :
    NamesUnique DD → (∀ π, PathOf DD τ π → length π ≤ f) → IsZeroCursor DD τ (zero_fuel DD f τ).
  Proof.
    intros Hnu. revert τ. induction f as [|f IH]; intros τ Hbound; simpl.
    - assert (Hno : ∀ κ, ¬ InFac DD τ κ).
      { intros κ Hf. destruct (InFac_TypeOfField τ κ Hnu Hf) as (τj & Htf & _).
        pose proof (Hbound [κ] (PathOf_cons _ _ _ _ _ Hf Htf (PathOf_nil _ _))). simpl in *. lia. }
      apply (IsZeroCursor_mk _ _ _ (λ _, τ)).
      + intros κ. rewrite lookup_empty. split; [by intros []|by intros ?%Hno].
      + intros κ c'. by rewrite lookup_empty.
      + intros κ c'. by rewrite lookup_empty.
    - set (L := (λ kt : Key * Ty, (kt.1, zero_fuel DD f kt.2)) <$> fac_keys DD τ).
      assert (HL : ∀ κ c', (list_to_map L : gmap Key cursor) !! κ = Some c' →
        ∃ τj, (κ, τj) ∈ fac_keys DD τ ∧ c' = zero_fuel DD f τj).
      { intros κ c' Hc'. apply elem_of_list_to_map_2, elem_of_list_fmap in Hc'
          as ([κ' τj] & [= -> ->] & Hin). eauto. }
      apply (IsZeroCursor_mk _ _ _ (fty_of τ)).
      + intros κ. rewrite InFac_iff_fac_keys. split.
        * intros [c' Hc']. destruct (HL _ _ Hc') as (τj & Hin & _).
          apply elem_of_list_fmap. by exists (κ, τj).
        * intros Hk. destruct (list_to_map L !! κ) eqn:Hl; [by eexists|].
          apply not_elem_of_list_to_map in Hl. exfalso. apply Hl.
          unfold L. rewrite <-list_fmap_compose. done.
      + intros κ c' Hc'. destruct (HL _ _ Hc') as (τj & Hin & ->).
        apply fac_keys_spec in Hin as [_ Htf]; [|done]. by rewrite (fty_of_TypeOfField _ _ _ Htf).
      + intros κ c' Hc'. destruct (HL _ _ Hc') as (τj & Hin & ->).
        apply fac_keys_spec in Hin as [Hf Htf]; [|done]. rewrite (fty_of_TypeOfField _ _ _ Htf).
        apply IH. intros π Hp. specialize (Hbound (κ :: π) (PathOf_cons _ _ _ _ _ Hf Htf Hp)).
        simpl in Hbound. lia.
  Qed.

  (** D2. Under [⊢data], [zero_cursor DD τ] is [zeroCursor(τ)], at every type
      (at an undeclared type, [Fac(τ)] is empty and it is [⟨0⟩]). *)
  Theorem zero_cursor_spec τ : WfDecl DD → IsZeroCursor DD τ (zero_cursor DD τ).
  Proof.
    intros Hwf. apply zero_fuel_spec; [apply Hwf|]. intros π Hp.
    eapply PathOf_length_bound; [apply Hwf|done].
  Qed.

  Corollary zero_cursor_exists τ : WfDecl DD → ∃ c, IsZeroCursor DD τ c.
  Proof. intros Hwf. exists (zero_cursor DD τ). by apply zero_cursor_spec. Qed.

  (** Every zero cursor of [τ] is [zero_cursor DD τ] (with the uniqueness
      theorem [IsZeroCursor_unique]). *)
  Corollary IsZeroCursor_eq_zero_cursor τ c :
    WfDecl DD → IsZeroCursor DD τ c ↔ c = zero_cursor DD τ.
  Proof.
    intros Hwf. split.
    - intros Hz. eapply IsZeroCursor_unique; [done|by apply zero_cursor_spec].
    - intros ->. by apply zero_cursor_spec.
  Qed.

  (** def:zerocursor's equation, for the computed cursor:
      [zeroCursor(τ) = ⟨0⟩ (K, j, zeroCursor(TypeOfField(K,j)))⃗] over
      [(K,j) ∈ Fac(τ)]. *)
  Theorem zero_cursor_eqn τ :
    WfDecl DD →
    cur_idx (zero_cursor DD τ) = 0 ∧
    ∀ κ c, cur_sub (zero_cursor DD τ) !! κ = Some c ↔
      ∃ τj, InFac DD τ κ ∧ TypeOfField DD (kcon κ) (kidx κ) τj ∧ c = zero_cursor DD τj.
  Proof.
    intros Hwf. pose proof (zero_cursor_spec τ Hwf) as Hz.
    apply IsZeroCursor_unfold in Hz as (Hi & Hdom & Hsub). split; [done|]. intros κ c. split.
    - intros Hc. destruct (Hsub _ _ Hc) as (τj & Htf & Hz). exists τj.
      split_and!; [apply Hdom; by eexists|done|by apply IsZeroCursor_eq_zero_cursor].
    - intros (τj & Hf & Htf & ->). destruct (proj2 (Hdom κ) Hf) as [c' Hc'].
      destruct (Hsub _ _ Hc') as (τj' & Htf' & Hz). rewrite Hc'.
      rewrite (TypeOfField_functional _ _ _ _ Htf Htf') in *. f_equal.
      by apply IsZeroCursor_eq_zero_cursor.
  Qed.

  (** The zero cursor is the only function satisfying def:zerocursor's
      equation: any [z] that does equals [zero_cursor DD] at every type. *)
  Theorem zero_cursor_unique_solution (z : Ty → cursor) :
    WfDecl DD →
    (∀ τ, cur_idx (z τ) = 0 ∧ ∀ κ c, cur_sub (z τ) !! κ = Some c ↔
       ∃ τj, InFac DD τ κ ∧ TypeOfField DD (kcon κ) (kidx κ) τj ∧ c = z τj) →
    ∀ τ, z τ = zero_cursor DD τ.
  Proof.
    intros Hwf Hz τ. apply IsZeroCursor_eq_zero_cursor; [done|].
    induction (WfDecl_Packs_wf Hwf τ) as [τ _ IH].
    apply IsZeroCursor_unfold. destruct (Hz τ) as [Hi Hsub]. split; [done|]. split.
    - intros κ. split.
      + intros [c Hc]. apply Hsub in Hc as (τj & Hf & _). done.
      + intros Hf. destruct (InFac_TypeOfField τ κ (wf_names_unique _ Hwf) Hf) as (τj & Htf & _).
        exists (z τj). apply Hsub. eauto.
    - intros κ c Hc. apply Hsub in Hc as (τj & Hf & Htf & ->). exists τj. split; [done|].
      apply IH. by eapply InFac_Packs.
  Qed.
End cursors.
