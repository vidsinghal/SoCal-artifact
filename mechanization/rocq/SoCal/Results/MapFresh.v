(** * Location maps that agree off fresh atoms

    Lean [Results/StoreFresh.lean] ([mres_agree], [mdef_agree], [endOf_agree],
    [memberReads_agree], [front_agree], [mfront_agree]) and the generic half
    of [Results/AllocPosStep.lean] ([allocPos_update_sub], [allocPos_mono],
    [MEnv.none_of_atom]).

    The D-LetLoc rules extend the location map by one key on a fresh atom:
    D-LetLoc-Start at a region's root, Advance-Tags, After and Advance-Field
    at the position they name. Resolution (def:mresolve) reads a location
    through its own atom only, so the extended map answers as the old one at
    every location built on any other atom. The statement is general: [M']
    agrees with [M] at every key whose atom lies outside a predicate [X]
    ([MAgreeOff X M M']), with no hypothesis on [X] or on the cursors.

    - Agreement ([*_off]): resolution, definedness, end cursors, member read
      sets, member boundaries and frontiers (both branches of [Front], the
      failure fallback included) are equivalent at a location whose atom is
      outside [X]; boundaries and frontiers also when the pending and
      consumable sets agree at that location. Realization of a constraint
      entry needs its key's atom and its source's atom outside [X].
    - One fresh key ([MRes_insert_*], [AllocPos_insert_*]): every old
      resolution survives; a resolution on the new atom is a projection of
      the new cursor along a path of the type at the key's position; the
      allocated positions grow by exactly the key's descendant cone
      ([KeyCone], lem:allocpos-cone), the [⊇] half at a cursor of the key's
      type; the write log carries over.
    - Names ([*_fresh_*]): an atom absent from [menv_names M] is the atom of
      no key of [M]; likewise for [locset_names], [cenv_names] (keys and
      sources) and the occurrence relation of an allocation environment
      (every location observation). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Names Envs
  Resolve Results.Resolve Traversal Typing Chains Alloc Results.AllocPosCone.

(** [M'] agrees with [M] at every key whose atom is outside [X]. *)
Definition MAgreeOff (X : Atom → Prop) (M M' : MEnv) : Prop :=
  ∀ l, ¬ X (loc_atom l) → M' !! l = M !! l.

Lemma MAgreeOff_sym X M M' : MAgreeOff X M M' → MAgreeOff X M' M.
Proof. intros H l Hl. by rewrite H. Qed.

Lemma MAgreeOff_mono (X Y : Atom → Prop) M M' : (∀ a, X a → Y a) → MAgreeOff X M M' → MAgreeOff Y M M'.
Proof. intros HXY H l Hl. apply H. intros Hx. by apply Hl, HXY. Qed.

(** One key on an atom of [X]. *)
Lemma MAgreeOff_insert (X : Atom → Prop) M k c : X (loc_atom k) → MAgreeOff X M (<[k := c]> M).
Proof. intros Hk l Hl. rewrite lookup_insert_ne; [done|]. intros ->. by apply Hl. Qed.

(** ** Names *)

Lemma elem_of_menv_names M n : n ∈ menv_names M ↔ ∃ l c, M !! l = Some c ∧ n ∈ loc_names l.
Proof.
  unfold menv_names. rewrite elem_of_list_join. split.
  - intros (ns & Hn & (l & -> & Hl)%elem_of_list_fmap). apply elem_of_list_fmap in Hl as ([l' c] & -> & Hl).
    apply elem_of_map_to_list in Hl. by exists l', c.
  - intros (l & c & Hl & Hn). exists (loc_names l). split; [done|]. apply elem_of_list_fmap. exists l.
    split; [done|]. apply elem_of_list_fmap. exists (l, c). split; [done|]. by apply elem_of_map_to_list.
Qed.

Lemma atom_in_loc_names l : NAtom (loc_atom l) ∈ loc_names l.
Proof. unfold loc_names. apply elem_of_list_here. Qed.

(** An atom [menv_names M] does not list is the atom of no key. *)
Lemma menv_fresh_keys M L : NAtom L ∉ menv_names M → ∀ l c, M !! l = Some c → loc_atom l ≠ L.
Proof. intros Hn l c Hl <-. apply Hn, elem_of_menv_names. exists l, c. split; [done|]. apply atom_in_loc_names. Qed.

Lemma menv_fresh_lookup M L l : NAtom L ∉ menv_names M → loc_atom l = L → M !! l = None.
Proof.
  intros Hn Hl. destruct (M !! l) as [c|] eqn:E; [|done]. exfalso. by apply (menv_fresh_keys M L Hn l c E).
Qed.

Lemma locset_fresh_atom (X : LocSet) L x : NAtom L ∉ locset_names X → x ∈ X → loc_atom x ≠ L.
Proof.
  intros Hn Hx <-. apply Hn. unfold locset_names. apply elem_of_list_join. exists (loc_names x).
  split; [apply atom_in_loc_names|]. apply elem_of_list_fmap. exists x. split; [done|]. by apply elem_of_elements.
Qed.

Lemma cenv_names_intro C l le n : C !! l = Some le → n ∈ loc_names l ∨ n ∈ locexpr_names le → n ∈ cenv_names C.
Proof.
  intros Hl Hn. unfold cenv_names. apply elem_of_list_join. exists (loc_names l ++ locexpr_names le).
  split; [by apply elem_of_app|]. apply elem_of_list_fmap. exists (l, le). split; [done|]. by apply elem_of_map_to_list.
Qed.

(** A source a location expression names is among its names. *)
Lemma le_source_names le l : le_source le = Some l → NAtom (loc_atom l) ∈ locexpr_names le.
Proof.
  destruct le as [R τ|l' K|[τ' l']|l' K j t]; simpl; intros [= <-]; apply elem_of_list_here.
Qed.

Lemma cenv_fresh_key C L l le : NAtom L ∉ cenv_names C → C !! l = Some le → loc_atom l ≠ L.
Proof. intros Hn Hl <-. apply Hn. apply (cenv_names_intro C l le); [done|]. left. apply atom_in_loc_names. Qed.

Lemma cenv_fresh_source C L l le l' : NAtom L ∉ cenv_names C → C !! l = Some le → le_source le = Some l' → loc_atom l' ≠ L.
Proof. intros Hn Hl Hs <-. apply Hn. apply (cenv_names_intro C l le); [done|]. right. by apply le_source_names. Qed.

Lemma cenv_fresh_lookup C L l : NAtom L ∉ cenv_names C → loc_atom l = L → C !! l = None.
Proof.
  intros Hn Hl. destruct (C !! l) as [le|] eqn:E; [|done]. exfalso. by apply (cenv_fresh_key C L l le Hn E).
Qed.

(** Every location an allocation environment observes carries an atom it
    holds. *)
Lemma aenv_fresh_observe DD Θ A L R π E : ¬ AEnvOcc A (NAtom L) → Observe DD Θ A R π (OLoc E) → loc_atom E ≠ L.
Proof.
  intros Hn (τR & _ & _ & [[_ ?]|(f & L' & Hf & HL & [= ->])]); [done|]. simpl. intros ->.
  apply Hn. exists R, (Started f). split; [done|]. right. by exists π, L.
Qed.

(** ** Agreement off [X] *)

Section agree.
  Context {DD : Decls} {Θ : Theta} (X : Atom → Prop) (M M' : MEnv) (HMM : MAgreeOff X M M').

  Lemma MRes_off l : ¬ X (loc_atom l) → ∀ c, MRes DD Θ M' l c ↔ MRes DD Θ M l c.
  Proof.
    intros Hl c. assert (E : ∀ π0, M' !! MkLoc (loc_atom l) (MkPos (pos_region (loc_pos l)) π0) =
      M !! MkLoc (loc_atom l) (MkPos (pos_region (loc_pos l)) π0)) by (intros π0; by apply HMM).
    unfold MRes. by setoid_rewrite E.
  Qed.

  Lemma MDef_off l : ¬ X (loc_atom l) → MDef DD Θ M' l ↔ MDef DD Θ M l.
  Proof. intros Hl. unfold MDef. by setoid_rewrite (MRes_off l Hl). Qed.

  Lemma EndOf_off S l : ¬ X (loc_atom l) → ∀ c, EndOf DD Θ S M' l c ↔ EndOf DD Θ S M l c.
  Proof. intros Hl c. unfold EndOf. by setoid_rewrite (MRes_off l Hl). Qed.

  Lemma MemberReads_off S l : ¬ X (loc_atom l) → ∀ Y, MemberReads DD Θ S M' l Y ↔ MemberReads DD Θ S M l Y.
  Proof. intros Hl Y. unfold MemberReads. by setoid_rewrite (MRes_off l Hl). Qed.

  (** Boundaries, with the pending and consumable sets agreeing at [l]. *)
  Lemma MemBoundary_off S N N' U U' l c :
    ¬ X (loc_atom l) → (l ∈ N' ↔ l ∈ N) → (l ∈ U' ↔ l ∈ U) →
    MemBoundary DD Θ S M' N' U' l c ↔ MemBoundary DD Θ S M N U l c.
  Proof. intros Hl HN HU. unfold MemBoundary. by rewrite HN, HU, (MRes_off l Hl c), (EndOf_off S l Hl c). Qed.

  (** Frontiers, both branches: the failure fallback reads traversal
      existence from the same resolved cursor at the same store. *)
  Lemma Front_off S N N' l c :
    ¬ X (loc_atom l) → (l ∈ N' ↔ l ∈ N) → Front DD Θ S M' N' l c ↔ Front DD Θ S M N l c.
  Proof. intros Hl HN. unfold Front. setoid_rewrite HN. by setoid_rewrite (MRes_off l Hl). Qed.

  (** Realization, at a key and a source outside [X]. *)
  Lemma Realizes_off S l le :
    ¬ X (loc_atom l) → (∀ l', le_source le = Some l' → ¬ X (loc_atom l')) →
    Realizes DD Θ S M' l le ↔ Realizes DD Θ S M l le.
  Proof.
    intros Hl Hs. split; intros H; revert Hs; destruct H; intros Hs; econstructor;
      try done; first [by apply (MRes_off l) | apply (MRes_off _); [by apply Hs|done]].
  Qed.
End agree.

(** ** One fresh key *)

Section insert.
  Context {DD : Decls} {Θ : Theta}.

  (** The atom of [k] is the atom of no key of [M]. *)
  Definition AtomFresh (M : MEnv) (L : Atom) : Prop := ∀ l c, M !! l = Some c → loc_atom l ≠ L.

  Lemma AtomFresh_names M L : NAtom L ∉ menv_names M → AtomFresh M L.
  Proof. exact (menv_fresh_keys M L). Qed.

  Lemma MAgreeOff_insert_atom M k c : MAgreeOff (λ a, a = loc_atom k) M (<[k := c]> M).
  Proof. by apply MAgreeOff_insert. Qed.

  (** Every old resolution survives. *)
  Lemma MRes_insert_old M k c l c' : AtomFresh M (loc_atom k) → MRes DD Θ M l c' → MRes DD Θ (<[k := c]> M) l c'.
  Proof. destruct k as [L ρ0]. destruct ρ0 as [R0 π0]. apply MRes_extend. Qed.

  Lemma MDef_insert_old M k c l : AtomFresh M (loc_atom k) → MDef DD Θ M l → MDef DD Θ (<[k := c]> M) l.
  Proof. intros Hf [c' H]. exists c'. by apply MRes_insert_old. Qed.

  (** A resolution on the new atom: a projection of [c] along a path of the
      type at [k]'s position, below that position. *)
  Lemma MRes_insert_new M k c ρ c' :
    AtomFresh M (loc_atom k) →
    MRes DD Θ (<[k := c]> M) (MkLoc (loc_atom k) ρ) c' ↔
    pos_region ρ = pos_region (loc_pos k) ∧
    ∃ π1 τR τ0, pos_path ρ = pos_path (loc_pos k) ++ π1 ∧ Θ !! pos_region (loc_pos k) = Some τR ∧
      TypeAt DD τR (pos_path (loc_pos k)) τ0 ∧ PathOf DD τ0 π1 ∧ proj c π1 = Some c'.
  Proof.
    destruct k as [L [R0 π0]]. simpl. intros Hf. split.
    - intros (π0' & π1 & τR & τ0 & c0 & Hk & Hp & HΘ & Ht & Hpo & Hc). simpl in *.
      destruct (decide (MkLoc L (MkPos (pos_region ρ) π0') = MkLoc L (MkPos R0 π0))) as [Heq|Hne].
      + injection Heq as Hr ->. rewrite Hr, lookup_insert in Hk. injection Hk as <-.
        split; [done|]. exists π1, τR, τ0. rewrite <-Hr. done.
      + rewrite lookup_insert_ne in Hk by done. exfalso. by apply (Hf _ _ Hk).
    - intros (Hr & π1 & τR & τ0 & Hp & HΘ & Ht & Hpo & Hc). exists π0, π1, τR, τ0, c. simpl.
      rewrite Hr, lookup_insert. split_and!; done.
  Qed.

  (** [⊆]: the allocated positions grow by at most [k]'s cone, for any map
      and any key. *)
  Lemma AllocPos_insert_sub M k c ρ : AllocPos DD Θ (<[k := c]> M) ρ → AllocPos DD Θ M ρ ∨ KeyCone (DD := DD) (Θ := Θ) k ρ.
  Proof.
    intros (Lx & c' & π0 & π1 & τR & τ0 & c0 & Hk & Hp & HΘ & Ht & Hpo & Hc). simpl in *.
    destruct (decide (MkLoc Lx (MkPos (pos_region ρ) π0) = k)) as [<-|Hne].
    - right. simpl. split; [done|]. by exists τR, τ0, π1.
    - left. rewrite lookup_insert_ne in Hk by done. exists Lx, c', π0, π1, τR, τ0, c0. done.
  Qed.

  (** Monotone: a fresh key changes no existing binding. *)
  Lemma AllocPos_insert_mono M k c ρ : AtomFresh M (loc_atom k) → AllocPos DD Θ M ρ → AllocPos DD Θ (<[k := c]> M) ρ.
  Proof. intros Hf (Lx & c' & H). exists Lx, c'. by apply MRes_insert_old. Qed.

  (** [=], at a cursor of the type at the key's position. *)
  Theorem AllocPos_insert_iff M k c τR τ0 ρ :
    AtomFresh M (loc_atom k) → Θ !! pos_region (loc_pos k) = Some τR → TypeAt DD τR (pos_path (loc_pos k)) τ0 →
    IsCursor DD τ0 c →
    AllocPos DD Θ (<[k := c]> M) ρ ↔ AllocPos DD Θ M ρ ∨ KeyCone (DD := DD) (Θ := Θ) k ρ.
  Proof.
    intros Hf HΘ Ht Hc. split; [apply AllocPos_insert_sub|]. intros [H|(Hr & τR' & τ0' & π1 & HΘ' & Ht' & Hpo & Hp)].
    - by apply AllocPos_insert_mono.
    - rewrite HΘ in HΘ'. injection HΘ' as <-. rewrite (TypeAt_functional _ _ _ _ Ht' Ht) in Hpo.
      destruct (proj2 (proj_defined_iff _ _ π1 Hc) Hpo) as [c' Hc'].
      exists (loc_atom k), c'. apply MRes_insert_new; [done|]. split; [done|]. by exists π1, τR, τ0.
  Qed.

  (** The write log at the larger set. *)
  Lemma WLog_mono (W W' : Pos → Prop) S : (∀ ρ, W ρ → W' ρ) → WLog W S → WLog W' S.
  Proof. intros HW [Hp Ho]. split; [|done]. intros e He. by apply HW, Hp. Qed.

  Lemma WLog_insert M k c S : AtomFresh M (loc_atom k) → WLog (AllocPos DD Θ M) S → WLog (AllocPos DD Θ (<[k := c]> M)) S.
  Proof. intros Hf. apply WLog_mono. intros ρ. by apply AllocPos_insert_mono. Qed.
End insert.
