(** * lem:output-atoms, and the atom support of a whole derivation

    Occurrence is counted propositionally: an atom occurs in an allocation
    environment when some family returns it at some path ([AEnvOcc]), with
    no finiteness of support; in a set or map when some member or entry
    names it. Throughout, "the judgment carries [L]" ([JIn]) is: [L] occurs
    in the subject or in one of the six inputs; at a clause judgment also
    in the scrutinee's located type, which T-Case hands every clause.

    Four containments are kept apart, each its own statement:
    - **outputs** ([JOut]), lem:output-atoms: [output_atoms];
    - **the result annotation** ([JRes]): [result_atoms];
    - **the rule's own instance data** ([RuleOcc]: T-Let's [mid],
      T-LetRegion's [A₂]/[U₂], T-Case's scrutinee type, T-Tags' chain-root
      atom, T-DataConstructor's chain atoms): [rule_atoms];
    - **every node's label** ([LabelOcc]: its inputs, subject, result,
      outputs and rule data) against the root: [support_atoms].

    Each needs a clause-complete derivation: a T-Case with no clause
    concludes at outputs and a result no premise constrains
    ([Examples.OutputAtoms.ex_zero_clause_outputs]). T-App's rule data are
    the declaration's own, kept fixed by renaming, and are not counted. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Chains Typing Results.Typing Rename
  Admission Coherent Results.Coherent Results.AllocDomain Results.Inversion.

(** ** Occurrence in the components *)

Definition OutOcc (Ω : AlCtx) (a : Name) : Prop :=
  AEnvOcc (ac_A Ω) a ∨ a ∈ locset_names (ac_N Ω) ∨ a ∈ locset_names (ac_U Ω).

Definition JIn (J : Judg) (L : Atom) : Prop :=
  match J with
  | JExp j => NAtom L ∈ expr_names (ej_e j) ∨ StaticOcc (ej_ty j) (ej_in j) (NAtom L)
  | JPat j => NAtom L ∈ pat_names (pj_pat j) ∨ StaticOcc (pj_ty j) (pj_in j) (NAtom L) ∨
              NAtom L ∈ lty_names (pj_scrut j)
  | _ => False
  end.

Definition JOut (J : Judg) (L : Atom) : Prop :=
  match J with JExp j => OutOcc (ej_out j) (NAtom L) | JPat j => OutOcc (pj_out j) (NAtom L) | _ => False end.

Definition JRes (J : Judg) (L : Atom) : Prop :=
  match J with JExp j => NAtom L ∈ lty_names (ej_t j) | JPat j => NAtom L ∈ lty_names (pj_t j) | _ => False end.

Definition RuleOcc (r : TRule) (L : Atom) : Prop :=
  match r with
  | RLet mid => OutOcc mid (NAtom L)
  | RLetRegion A2 U2 => AEnvOcc A2 (NAtom L) ∨ NAtom L ∈ locset_names U2
  | RCase s => NAtom L ∈ lty_names s
  | RTags _ L0 => L = L0
  | RData _ Ls Ls' => L ∈ Ls ∨ L ∈ Ls'
  | _ => False
  end.

Definition LabelOcc (lab : TLabel) (L : Atom) : Prop :=
  JIn (lconcl lab) L ∨ JOut (lconcl lab) L ∨ JRes (lconcl lab) L ∨ RuleOcc (lrule lab) L.

Definition IsExpOrPat (J : Judg) : Prop := match J with JExp _ | JPat _ => True | _ => False end.

(** ** Names *)

Lemma elem_of_loc_names l a : a ∈ loc_names l ↔ a = NAtom (loc_atom l) ∨ a = NRegion (pos_region (loc_pos l)).
Proof. unfold loc_names, pos_names. set_solver. Qed.

Lemma elem_of_locset_names X a : a ∈ locset_names X ↔ ∃ l, l ∈ X ∧ a ∈ loc_names l.
Proof.
  unfold locset_names. rewrite elem_of_list_join. split.
  - intros (ns & Ha & (l & -> & Hl)%elem_of_list_fmap). exists l. split; [by apply elem_of_elements|done].
  - intros (l & Hl & Ha). exists (loc_names l). split; [done|]. apply elem_of_list_fmap. exists l.
    split; [done|]. by apply elem_of_elements.
Qed.

Lemma atom_locset X L : NAtom L ∈ locset_names X ↔ ∃ l, l ∈ X ∧ loc_atom l = L.
Proof.
  rewrite elem_of_locset_names. split.
  - intros (l & Hl & [[= ->]|?]%elem_of_loc_names); [by exists l|discriminate].
  - intros (l & Hl & <-). exists l. split; [done|]. apply elem_of_loc_names. by left.
Qed.

Lemma atom_loc_names l L : NAtom L ∈ loc_names l ↔ L = loc_atom l.
Proof. rewrite elem_of_loc_names. split; [intros [[= ->]|?]; [done|discriminate]|intros ->; by left]. Qed.

Lemma elem_of_cenv_names C a :
  a ∈ cenv_names C ↔ ∃ l le, C !! l = Some le ∧ (a ∈ loc_names l ∨ a ∈ locexpr_names le).
Proof.
  unfold cenv_names. rewrite elem_of_list_join. split.
  - intros (ns & Ha & ([l le] & -> & Hl)%elem_of_list_fmap). apply elem_of_map_to_list in Hl.
    exists l, le. split; [done|]. by apply elem_of_app.
  - intros (l & le & Hl & Ha). exists (loc_names l ++ locexpr_names le). split; [by apply elem_of_app|].
    apply elem_of_list_fmap. exists (l, le). split; [done|]. by apply elem_of_map_to_list.
Qed.

Lemma cenv_names_insert C l le a :
  a ∈ cenv_names (<[l := le]> C) → a ∈ loc_names l ∨ a ∈ locexpr_names le ∨ a ∈ cenv_names C.
Proof.
  intros (l' & le' & Hl & Ha)%elem_of_cenv_names. apply lookup_insert_Some in Hl as [[<- <-]|[_ Hl]].
  - destruct Ha; [by left|by right; left].
  - right; right. apply elem_of_cenv_names. by exists l', le'.
Qed.

Lemma cenv_key_atom C l le : C !! l = Some le → NAtom (loc_atom l) ∈ cenv_names C.
Proof. intros H. apply elem_of_cenv_names. exists l, le. split; [done|]. left. by apply atom_loc_names. Qed.

Lemma OutOcc_proper Ω1 Ω2 a : AlCtxEq Ω1 Ω2 → OutOcc Ω1 a → OutOcc Ω2 a.
Proof.
  destruct Ω1, Ω2. intros (HA & HN & HU). simpl in *. subst.
  intros [H|H]; [left; by apply (AEnvOcc_proper _ _ _ HA)|by right].
Qed.

(** A chain root is the location itself, or a location some [advanceField]
    entry of [C] names. *)
Lemma chainroot_atoms C l r : ChainRoot C l r → loc_atom r = loc_atom l ∨ NAtom (loc_atom r) ∈ cenv_names C.
Proof.
  induction 1 as [l Hl|l l' K k t r Hc Hpos Hr IH]; [by left|].
  destruct IH as [Heq|Hin]; [|by right]. right. apply elem_of_cenv_names. exists l, (LAdvField l' K k t).
  split; [done|]. right. simpl. rewrite Heq. by left.
Qed.

(** ** Facts used at every node *)

(** The value premises' and the expression premises' inputs, read at the
    node's own six inputs. *)
Lemma StaticOcc_same G Ω Ω' a : AlCtxEq Ω' Ω → StaticOcc G Ω' a → StaticOcc G Ω a.
Proof.
  destruct Ω, Ω'. intros (HA & HN & HU). simpl in *. subst. unfold StaticOcc. simpl.
  rewrite (AEnvOcc_proper _ _ _ HA). done.
Qed.

Lemma val_names_args v args L : v ∈ args → NAtom L ∈ val_names v → NAtom L ∈ mjoin (val_names <$> args).
Proof. intros Hv Hn. apply elem_of_list_join. exists (val_names v). split; [done|]. by apply elem_of_list_fmap_1. Qed.

(** Allocation updates read through [AEnvEq] add only the atom they write. *)
Section ops.
  Context {DD : Decls} {Θ : Theta}.

  Lemma optrel_start_occ A R L A1 La :
    opt_rel AEnvEq (a_start DD Θ A R L) (Some A1) → AEnvOcc A1 (NAtom La) → La = L ∨ AEnvOcc A (NAtom La).
  Proof.
    destruct (a_start DD Θ A R L) as [A0|] eqn:E; [|done]. simpl. intros Heq Ho.
    apply (AEnvOcc_proper _ _ _ (symmetry Heq)) in Ho. apply (a_start_occ (DD := DD) (Θ := Θ) A R L A0) in Ho as [?|[?|?]]; [discriminate|by left; simplify_eq|right; by eapply AEnvOcc_delete_sub|done].
  Qed.

  Lemma optrel_desc_occ A R π L A1 La :
    opt_rel AEnvEq (a_desc DD Θ A R π L) (Some A1) → AEnvOcc A1 (NAtom La) → La = L ∨ AEnvOcc A (NAtom La).
  Proof.
    destruct (a_desc DD Θ A R π L) as [A0|] eqn:E; [|done]. simpl. intros Heq Ho.
    apply (AEnvOcc_proper _ _ _ (symmetry Heq)) in Ho.
    destruct (a_desc_occ_elim (DD := DD) (Θ := Θ) A R π L A0 _ E Ho) as [?|?]; [left; by simplify_eq|by right].
  Qed.

  Lemma optrel_point_occ A R π L A1 La :
    opt_rel AEnvEq (a_point DD Θ A R π L) (Some A1) → AEnvOcc A1 (NAtom La) → La = L ∨ AEnvOcc A (NAtom La).
  Proof.
    destruct (a_point DD Θ A R π L) as [A0|] eqn:E; [|done]. simpl. intros Heq Ho.
    apply (AEnvOcc_proper _ _ _ (symmetry Heq)) in Ho.
    destruct (a_point_occ_elim (DD := DD) (Θ := Θ) A R π L A0 _ E Ho) as [?|?]; [left; by simplify_eq|by right].
  Qed.

  Lemma optrel_insert_occ A R A1 La :
    opt_rel AEnvEq (a_insert A R) (Some A1) → AEnvOcc A1 (NAtom La) → AEnvOcc A (NAtom La).
  Proof.
    destruct (a_insert A R) as [A0|] eqn:E; [|done]. simpl. intros Heq Ho.
    apply (AEnvOcc_proper _ _ _ (symmetry Heq)) in Ho.
    apply (a_insert_occ A R A0 _ E) in Ho as [?|?]; [discriminate|done].
  Qed.
End ops.

Section atoms.
  Context {DD : Decls} {FD : list FunDecl}.

  (** The support statement at a node, from the node's own facts and its
      children's. *)
  Lemma supp_node lab ks :
    (∀ L, LabelOcc lab L → JIn (lconcl lab) L) →
    (∀ i k L, ks !! i = Some k → JIn (tconcl k) L → JIn (lconcl lab) L) →
    Forall (λ k, ∀ p lab' L, label_at k p = Some lab' → LabelOcc lab' L → JIn (tconcl k) L) ks →
    ∀ p lab' L, label_at (RNode lab ks) p = Some lab' → LabelOcc lab' L → JIn (lconcl lab) L.
  Proof.
    intros Hown Hch Hks [|i p] lab' L Hl Ho.
    - unfold label_at in Hl. simpl in Hl. injection Hl as <-. by apply Hown.
    - unfold label_at in Hl. rewrite subtree_at_cons in Hl. simpl in Hl.
      destruct (ks !! i) as [k|] eqn:Hk; [|done]. simpl in Hl.
      apply (Hch i k L Hk). rewrite Forall_forall in Hks. apply (Hks k ltac:(by eapply elem_of_list_lookup_2) p lab');
        [|done]. unfold label_at. by destruct (subtree_at k p).
  Qed.

  Definition AtomsAt (t : rtree TLabel) : Prop :=
    (∀ L, JOut (tconcl t) L → JIn (tconcl t) L) ∧
    (∀ L, JRes (tconcl t) L → JIn (tconcl t) L) ∧
    (∀ p lab L, label_at t p = Some lab → LabelOcc lab L → JIn (tconcl t) L).

  (** A node with one premise child, its inputs, outputs and result read
      off that child. *)
  Lemma one_child lab k :
    AtomsAt k →
    (∀ L, JIn (tconcl k) L → JIn (lconcl lab) L) →
    (∀ L, JOut (lconcl lab) L → JOut (tconcl k) L) →
    (∀ L, JRes (lconcl lab) L → JRes (tconcl k) L) →
    (∀ L, RuleOcc (lrule lab) L → JIn (lconcl lab) L) →
    AtomsAt (RNode lab [k]).
  Proof.
    intros (Ho & Hr & Hs) Hci Hout Hres Hrule. unfold AtomsAt, tconcl. simpl.
    assert (Hout' : ∀ L, JOut (lconcl lab) L → JIn (lconcl lab) L) by (intros L H; by apply Hci, Ho, Hout).
    assert (Hres' : ∀ L, JRes (lconcl lab) L → JIn (lconcl lab) L) by (intros L H; by apply Hci, Hr, Hres).
    split_and!; [done|done|]. apply supp_node.
    - intros L [H|[H|[H|H]]]; [done|by apply Hout'|by apply Hres'|by apply Hrule].
    - intros [|i] k' L Hk' Hin; [injection Hk' as <-; by apply Hci|done].
    - by constructor.
  Qed.

  Local Ltac in_e := left; simpl; repeat (rewrite elem_of_cons || rewrite elem_of_app); eauto 10.

  (** Every expression-premise child's inputs from its ExpPrem. *)
  Local Lemma exp_child_in Θ G e t PO c L PA PN PU :
    ExpPrem Θ (eq G) PA PN PU e t PO c → JIn c L →
    ∃ A N U O, c = JExp (MkEJ Θ G (MkAlCtx A N U) e t O) ∧ PA A ∧ PN N ∧ PU U ∧ PO O ∧
      (NAtom L ∈ expr_names e ∨ StaticOcc G (MkAlCtx A N U) (NAtom L)).
  Proof.
    intros H Hin. apply ExpPrem_inv in H as (G' & A & N & U & O & -> & <- & HA & HN & HU & HO).
    by exists A, N, U, O.
  Qed.

  Theorem tree_atoms t :
    TValid DD FD t → ClauseComplete t → IsExpOrPat (tconcl t) → AtomsAt t.
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc Hep.
    pose proof Hv as Hv'. apply TValid_node in Hv' as [_ Hks].
    assert (IHk : ∀ i k, ks !! i = Some k → IsExpOrPat (tconcl k) → AtomsAt k).
    { intros i k Hk He. rewrite Forall_forall in IH, Hks.
      apply IH; [by eapply elem_of_list_lookup_2|by apply Hks; eapply elem_of_list_lookup_2|
        by eapply ClauseComplete_child|done]. }
    assert (IHsupp : Forall (λ k, ∀ p lab' L, label_at k p = Some lab' → LabelOcc lab' L → JIn (tconcl k) L) ks →
      (∀ L, LabelOcc lab L → JIn (lconcl lab) L) → (∀ i k L, ks !! i = Some k → JIn (tconcl k) L → JIn (lconcl lab) L) →
      AtomsAt (RNode lab ks) → AtomsAt (RNode lab ks)) by done.
    pose proof (TValid_shape _ _ Hv) as Hs.
    destruct Hs as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - (* T-Var *)
      apply adequacy_Var in Hv as [Hr ->]. unfold AtomsAt, tconcl. simpl. destruct j as [Θ [Γ Σ C] Ω e t Ω']. simpl in *.
      destruct e as [[x|]| | | | | |]; try done. destruct Hr as (Hx & _ & _ & HΩ).
      assert (Ho : ∀ L, OutOcc Ω' (NAtom L) → StaticOcc (MkTyCtx Γ Σ C) Ω (NAtom L)).
      { intros L H. destruct Ω, Ω'. destruct HΩ as (HA & HN & HU). simpl in *. subst.
        unfold StaticOcc. simpl. destruct H as [H|[H|H]]; [do 3 right; left; by apply (AEnvOcc_proper _ _ _ HA)|eauto 10|eauto 10]. }
      assert (Hres : ∀ L, NAtom L ∈ lty_names t → StaticOcc (MkTyCtx Γ Σ C) Ω (NAtom L)).
      { intros L H. left. simpl. apply elem_of_tenv_names. exists x, t. by split; [|right]. }
      split_and!; [intros L H; right; by apply Ho|intros L H; right; by apply Hres|].
      intros [|i p] lab' L Hl Ho'; [|unfold label_at in Hl; simpl in Hl; discriminate Hl].
      unfold label_at in Hl. simpl in Hl. injection Hl as <-.
      destruct Ho' as [H|[H|[H|H]]]; simpl in H; [done|right; by apply Ho|right; by apply Hres|done].
    - (* T-Concrete-Loc *)
      apply adequacy_ConcLoc in Hv as [Hr ->]. unfold AtomsAt, tconcl. simpl. destruct j as [Θ [Γ Σ C] Ω e t Ω']. simpl in *.
      destruct e as [[|l]| | | | | |]; try done. destruct Hr as (Hl & _ & _ & HΩ).
      assert (Ho : ∀ L, OutOcc Ω' (NAtom L) → StaticOcc (MkTyCtx Γ Σ C) Ω (NAtom L)).
      { intros L H. destruct Ω, Ω'. destruct HΩ as (HA & HN & HU). simpl in *. subst.
        unfold StaticOcc. simpl. destruct H as [H|[H|H]]; [do 3 right; left; by apply (AEnvOcc_proper _ _ _ HA)|eauto 10|eauto 10]. }
      assert (Hres : ∀ L, NAtom L ∈ lty_names t → NAtom L ∈ loc_names l) by (intros L H; unfold lty_names in H; by rewrite Hl in H).
      split_and!; [intros L H; right; by apply Ho|intros L H; left; by apply Hres|].
      intros [|i p] lab' L Hl' Ho'; [|unfold label_at in Hl'; simpl in Hl'; discriminate Hl'].
      unfold label_at in Hl'. simpl in Hl'. injection Hl' as <-.
      destruct Ho' as [H|[H|[H|H]]]; simpl in H; [done|right; by apply Ho|left; by apply Hres|done].
    - (* T-App *)
      destruct Hs as (ts & xs & ef & Θ & G & Ω & f & locs & args & t & Ω' & ->).
      pose proof Hv as Hv2. apply adequacy_App in Hv2 as (Hr & Hlen & Hk). unfold AtomsAt, tconcl. simpl.
      destruct G as [Γ Σ C], Ω as [A N U], Ω' as [A' N' U'].
      destruct Hr as (_ & _ & _ & _ & _ & _ & Hloc & _ & _ & _ & _ & _ & HA & HN & HU).
      assert (Hlocs : ∀ L, NAtom L ∈ lty_names t → NAtom L ∈ expr_names (EApp f locs args)).
      { intros L H. simpl. apply elem_of_cons. right. apply elem_of_app. left. apply elem_of_list_join.
        exists (loc_names (lty_loc t)). split; [done|]. apply elem_of_list_fmap_1. by eapply elem_of_list_lookup_2. }
      assert (Ho : ∀ L, OutOcc (MkAlCtx A' N' U') (NAtom L) → JIn (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EApp f locs args) t (MkAlCtx A' N' U'))) L).
      { intros L [H|[H|H]]; simpl in H.
        - right. do 3 right; left. by apply (AEnvOcc_proper _ _ _ HA).
        - apply atom_locset in H as (l & Hl & <-). apply HN in Hl as [Hl _]. right. do 4 right; left.
          apply atom_locset. by exists l.
        - apply atom_locset in H as (l & Hl & <-). rewrite HU in Hl. apply elem_of_union in Hl as [Hl|Hl%elem_of_singleton]; [|subst l].
          + right. do 5 right. apply atom_locset. by exists l.
          + left. apply Hlocs. by apply atom_loc_names. }
      assert (Hch : ∀ i k L, ks !! i = Some k → JIn (tconcl k) L →
                JIn (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EApp f locs args) t (MkAlCtx A' N' U'))) L).
      { intros i k L Hki Hin. destruct (lookup_lt_is_Some_2 args i) as [v Hv0]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
        destruct (Hk i v k Hv0 Hki) as (_ & a & l' & _ & _ & Hp).
        destruct (exp_child_in _ _ _ _ _ _ L _ _ _ Hp Hin) as (A0 & N0 & U0 & O & Hc0 & HA0 & <- & <- & _ & [Hn|Hn]).
        - left. simpl. apply elem_of_cons. right. apply elem_of_app. right.
          by apply (val_names_args v); [eapply elem_of_list_lookup_2|].
        - right. eapply StaticOcc_same; [|exact Hn]. split_and!; simpl; [by symmetry|done|done]. }
      split_and!; [done|intros L H; left; by apply Hlocs|].
      apply supp_node; [|done|].
      + intros L [H|[H|[H|H]]]; [done|by apply Ho|left; by apply Hlocs|done].
      + rewrite Forall_forall. intros k Hkin. destruct (elem_of_list_lookup_1 _ _ Hkin) as [i Hi].
        destruct (lookup_lt_is_Some_2 args i) as [v Hv0]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
        destruct (Hk i v k Hv0 Hi) as (_ & a & l' & _ & _ & Hp). apply ExpPrem_inv in Hp as (? & ? & ? & ? & ? & Hc & _).
        exact (proj2 (proj2 (IHk i k Hi ltac:(by rewrite Hc)))).
    - (* T-DataConstructor *)
      destruct Hs as (τs & Ls & Ls' & Θ & G & Ω & K & l & args & t & Ω' & ->).
      pose proof Hv as Hv2. apply adequacy_Data in Hv2 as (Hr & Hlen & Hk). unfold AtomsAt, tconcl. simpl.
      destruct G as [Γ Σ C], Ω as [A N U], Ω' as [A' N' U'].
      destruct Hr as (Hl & _ & _ & _ & HLs & HLs' & Hc1 & Hc2 & Hc3 & _ & _ & _ & _ & _ & _ & _ & _ & HA & HN & HU).
      set (J := JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K l args) t (MkAlCtx A' N' U'))).
      assert (Hsub : ∀ L, L = loc_atom l → JIn J L).
      { intros L ->. left. simpl. set_solver. }
      assert (Ho : ∀ L, OutOcc (MkAlCtx A' N' U') (NAtom L) → JIn J L).
      { intros L [H|[H|H]]; simpl in H.
        - destruct (optrel_desc_occ _ _ _ _ _ _ HA H) as [->|H']; [by apply Hsub|right; do 3 right; by left].
        - apply atom_locset in H as (x & Hx & <-). apply HN in Hx as (Hx & _). right; do 4 right; left.
          apply atom_locset. by exists x.
        - apply atom_locset in H as (x & Hx & <-). apply HU in Hx as [(Hx & _)| ->]; [|by apply Hsub].
          right; do 5 right. apply atom_locset. by exists x. }
      assert (Hres : ∀ L, NAtom L ∈ lty_names t → JIn J L).
      { intros L H. unfold lty_names in H. rewrite Hl in H. apply atom_loc_names in H. by apply Hsub. }
      assert (Hrule : ∀ L, L ∈ Ls ∨ L ∈ Ls' → JIn J L).
      { intros L [HL|HL]; apply elem_of_list_lookup in HL as [i Hi].
        - assert (Hlt : i < num_factored τs (lty_ty t)) by (rewrite <-HLs; by eapply lookup_lt_Some).
          destruct (Hc1 (S i) ltac:(lia) ltac:(lia)) as (aj & aj1 & τj & Haj & _ & _ & HC).
          simpl in Haj. rewrite Hi in Haj. injection Haj as <-. right; right; right; left.
          exact (cenv_key_atom _ _ _ HC).
        - assert (Hlt : i < length args - num_factored τs (lty_ty t)) by (rewrite <-HLs'; by eapply lookup_lt_Some).
          destruct i as [|i].
          + destruct (Hc2 ltac:(lia)) as (a0 & am & Ha0 & _ & HC). rewrite Hi in Ha0. injection Ha0 as <-.
            right; right; right; left. exact (cenv_key_atom _ _ _ HC).
          + destruct (Hc3 (S i) ltac:(lia) ltac:(lia)) as (ak & ak1 & Hak & _ & HC). rewrite Hi in Hak. injection Hak as <-.
            right; right; right; left. exact (cenv_key_atom _ _ _ HC). }
      assert (Hval : ∀ i k, ks !! i = Some k → ∃ v Ac Oc t', args !! i = Some v ∧
                tconcl k = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ac (EVal v) t' Oc) ∧ AlCtxEq Ac (MkAlCtx A N U)).
      { intros i k Hki. destruct (lookup_lt_is_Some_2 args i) as [v Hv0]; [rewrite <-Hlen; by eapply lookup_lt_Some|].
        destruct (Hk i v k Hv0 Hki) as (_ & H1 & H2). destruct (decide (i < num_factored τs (lty_ty t))) as [Hm|Hm].
        - destruct (H1 Hm) as (τj & _ & Hp). apply ExpPrem_inv in Hp as (G' & A0 & N0 & U0 & O & Hc & <- & HA0 & <- & <- & _).
          exists v, (MkAlCtx A0 N U), O. eexists. split_and!; [done|exact Hc|]. split_and!; simpl; [by symmetry|done|done].
        - destruct (H2 ltac:(lia)) as (a & _ & Hp). apply ExpPrem_inv in Hp as (G' & A0 & N0 & U0 & O & Hc & <- & HA0 & <- & <- & _).
          exists v, (MkAlCtx A0 N U), O. eexists. split_and!; [done|exact Hc|]. split_and!; simpl; [by symmetry|done|done]. }
      assert (Hch : ∀ i k L, ks !! i = Some k → JIn (tconcl k) L → JIn J L).
      { intros i k L Hki Hin. destruct (Hval i k Hki) as (v & Ac & Oc & t' & Hvi & Hc & HΩ). rewrite Hc in Hin.
        destruct Hin as [Hn|Hn].
        - left. simpl. do 2 apply elem_of_list_further. by apply (val_names_args v); [eapply elem_of_list_lookup_2|].
        - right. by eapply StaticOcc_same. }
      split_and!; [done|done|].
      apply supp_node; [intros L [H|[H|[H|H]]]; [done|by apply Ho|by apply Hres|by apply Hrule]|done|].
      rewrite Forall_forall. intros k Hkin. destruct (elem_of_list_lookup_1 _ _ Hkin) as [i Hi].
      destruct (Hval i k Hi) as (v & Ac & Oc & t' & _ & Hc & _).
      exact (proj2 (proj2 (IHk i k Hi ltac:(by rewrite Hc)))).
    - (* T-Let *)
      destruct Hs as (mid & Θ & Γ & Σ & C & Ω & x & t1 & e1 & e2 & t & Ω' & ->).
      pose proof Hv as Hv2. apply adequacy_Let in Hv2 as (k0 & k1 & -> & Hv0 & Hv1 & H0 & H1). unfold AtomsAt, tconcl. simpl.
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & E0 & <- & HA0 & <- & <- & HO0).
      apply ExpPrem_inv in H1 as (G1 & A1 & N1 & U1 & O1 & E1 & <- & HA1 & HN1 & HU1 & HO1).
      destruct (IHk 0 k0 eq_refl ltac:(by rewrite E0)) as (Ho0 & Hr0 & Hs0).
      destruct (IHk 1 k1 eq_refl ltac:(by rewrite E1)) as (Ho1 & Hr1 & Hs1).
      rewrite E0 in Ho0, Hr0. rewrite E1 in Ho1, Hr1.
      set (J := JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 e1 e2) t Ω')).
      assert (Ci0 : ∀ L, JIn (tconcl k0) L → JIn J L).
      { intros L Hin. rewrite E0 in Hin. destruct Hin as [Hn|Hn].
        - left. simpl. set_solver.
        - right. apply (StaticOcc_same _ _ (MkAlCtx A0 (ac_N Ω) (ac_U Ω))); [|done]. destruct Ω.
          split_and!; simpl in *; [by symmetry|done|done]. }
      assert (Mid : ∀ L, OutOcc mid (NAtom L) → JIn J L).
      { intros L H. apply Ci0. rewrite E0. apply Ho0. simpl. eapply OutOcc_proper; [|exact H]. by symmetry. }
      assert (Ci1 : ∀ L, JIn (tconcl k1) L → JIn J L).
      { intros L Hin. rewrite E1 in Hin. destruct Hin as [Hn|Hn].
        - left. simpl. set_solver.
        - destruct Hn as [Hn|[Hn|[Hn|[Hn|[Hn|Hn]]]]]; simpl in Hn.
          + apply tenv_names_insert in Hn as [Hn|[Hn|Hn]]; [discriminate|left; simpl; set_solver|right; by left].
          + apply atom_locset in Hn as (y & Hy & <-). apply elem_of_union in Hy as [Hy|Hy%elem_of_singleton].
            * right; right; left. apply atom_locset. by exists y.
            * subst y. left. simpl. set_solver.
          + right; right; right; by left.
          + apply Mid. left. simpl. by apply (AEnvOcc_proper _ _ _ (symmetry HA1)).
          + apply Mid. right; left. by rewrite HN1.
          + apply Mid. right; right. by rewrite HU1. }
      split_and!.
      + intros L H. apply Ci1. rewrite E1. apply Ho1. simpl. eapply OutOcc_proper; [|exact H]. by symmetry.
      + intros L H. apply Ci1. rewrite E1. by apply Hr1.
      + apply supp_node.
        * intros L [H|[H|[H|H]]]; [done| | |by apply Mid].
          -- apply Ci1. rewrite E1. apply Ho1. simpl. eapply OutOcc_proper; [|exact H]. by symmetry.
          -- apply Ci1. rewrite E1. by apply Hr1.
        * intros [|[|i]] k L Hki Hin; simpl in Hki; try done; injection Hki as <-; [by apply Ci0|by apply Ci1].
        * by repeat constructor.
    - (* T-Pattern *)
      destruct Hs as (Θ & s & Γ & Σ & C & Ω & K & bs & e & t & Ω' & ->).
      pose proof Hv as Hv2. apply adequacy_Pattern in Hv2 as (Hrp & k & -> & Hvk & Hp).
      apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Ek & <- & HAk & <- & <- & HOk).
      apply one_child; [apply (IHk 0 k eq_refl); by rewrite Ek| | | |done].
      + intros L Hin. rewrite Ek in Hin. destruct Hin as [Hn|Hn].
        * left. simpl. apply elem_of_app. by right.
        * destruct Hn as [Hn|[Hn|[Hn|[Hn|[Hn|Hn]]]]]; simpl in Hn.
          -- apply tenv_names_bind_vars in Hn as [Hn|(b & Hb & [Hn|Hn])]; [right; left; by left|discriminate|].
             left. by eapply elem_of_pat_names_binder.
          -- unfold bind_locs in Hn. apply atom_locset in Hn as (y & Hy & <-).
             apply elem_of_union in Hy as [Hy|(b & -> & Hb)%elem_of_list_to_set%elem_of_list_fmap].
             ++ right; left; right; left. apply atom_locset. by exists y.
             ++ left. eapply elem_of_pat_names_binder; [done|]. by apply atom_loc_names.
          -- right; left; right; right; by left.
          -- right; left; do 3 right; left. simpl. by apply (AEnvOcc_proper _ _ _ (symmetry HAk)).
          -- right; left; do 4 right; by left.
          -- right; left; do 5 right. done.
      + intros L H. rewrite Ek. simpl in *. eapply OutOcc_proper; [|exact H]. by symmetry.
      + intros L H. by rewrite Ek.
    - (* T-Case *)
      destruct Hs as (s & Θ & G & Ω & v & pats & t & Ω' & ->).
      pose proof Hv as Hv2. apply adequacy_Case in Hv2 as (Hrc & Hlen & (k0 & Hk0 & Hv0 & H0) & Hcl). unfold AtomsAt, tconcl. simpl.
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & E0 & <- & HA0 & <- & <- & HO0).
      destruct (IHk 0 k0 Hk0 ltac:(by rewrite E0)) as (Ho0 & Hr0 & Hs0). rewrite E0 in Ho0, Hr0.
      set (J := JExp (MkEJ Θ G Ω (ECase v pats) t Ω')).
      assert (Ci0 : ∀ L, JIn (tconcl k0) L → JIn J L).
      { intros L Hin. rewrite E0 in Hin. destruct Hin as [Hn|Hn].
        - left. simpl. set_solver.
        - right. apply (StaticOcc_same _ _ (MkAlCtx A0 (ac_N Ω) (ac_U Ω))); [|done]. destruct Ω.
          split_and!; simpl in *; [by symmetry|done|done]. }
      assert (Sin : ∀ L, NAtom L ∈ lty_names s → JIn J L) by (intros L H; apply Ci0; rewrite E0; by apply Hr0).
      assert (Ccl : ∀ i p k, pats !! i = Some p → ks !! S i = Some k →
                ∃ Ac Oc, tconcl k = JPat (MkPJ Θ s G Ac p t Oc) ∧ AlCtxEq Oc Ω' ∧ TValid DD FD k ∧
                  ∀ L, JIn (tconcl k) L → JIn J L).
      { intros i p k Hp Hk. destruct (Hcl i p k Hp Hk) as [Hvk Hpp].
        apply PatPrem_inv in Hpp as (G1 & A1 & N1 & U1 & O1 & E1 & <- & HA1 & <- & <- & HO1).
        exists (MkAlCtx A1 (ac_N Ω) (ac_U Ω)), O1. split_and!; [done|done|done|].
        intros L Hin. rewrite E1 in Hin. destruct Hin as [Hn|[Hn|Hn]].
        - left. by eapply elem_of_case_names.
        - right. apply (StaticOcc_same _ _ (MkAlCtx A1 (ac_N Ω) (ac_U Ω))); [|done]. destruct Ω.
          split_and!; simpl in *; [by symmetry|done|done].
        - by apply Sin. }
      pose proof (proj1 (ClauseComplete_node _ _) Hcc) as [Hn1 _]. specialize (Hn1 (length pats) eq_refl).
      destruct (lookup_lt_is_Some_2 pats 0) as [p0 Hp0]; [lia|].
      destruct (lookup_lt_is_Some_2 ks 1) as [k1 Hk1]; [lia|].
      destruct (Ccl 0 p0 k1 Hp0 Hk1) as (Ac & Oc & E1 & HOc & Hv1 & Ci1).
      destruct (IHk 1 k1 Hk1 ltac:(by rewrite E1)) as (Ho1 & Hr1 & _). rewrite E1 in Ho1, Hr1.
      assert (Hout : ∀ L, OutOcc Ω' (NAtom L) → JIn J L).
      { intros L H. apply Ci1. rewrite E1. apply Ho1. simpl. eapply OutOcc_proper; [|exact H]. by symmetry. }
      assert (Hres : ∀ L, NAtom L ∈ lty_names t → JIn J L) by (intros L H; apply Ci1; rewrite E1; by apply Hr1).
      split_and!; [done|done|].
      apply supp_node; [intros L [H|[H|[H|H]]]; [done|by apply Hout|by apply Hres|by apply Sin]| |].
      + intros [|i] k L Hki Hin; [rewrite Hk0 in Hki; injection Hki as <-; by apply Ci0|].
        destruct (lookup_lt_is_Some_2 pats i) as [p Hp]; [apply lookup_lt_Some in Hki; lia|].
        destruct (Ccl i p k Hp Hki) as (? & ? & _ & _ & _ & Ci). by apply Ci.
      + rewrite Forall_forall. intros k Hkin. destruct (elem_of_list_lookup_1 _ _ Hkin) as [[|i] Hi].
        * rewrite Hk0 in Hi. injection Hi as <-. exact Hs0.
        * destruct (lookup_lt_is_Some_2 pats i) as [p Hp]; [apply lookup_lt_Some in Hi; lia|].
          destruct (Ccl i p k Hp Hi) as (? & ? & Ec & _ & _ & _).
          exact (proj2 (proj2 (IHk (S i) k Hi ltac:(by rewrite Ec)))).
    - (* T-LetLoc-Start *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & R & τ & e & t & Ω' & ->).
      pose proof Hv as Hv2. apply adequacy_Start in Hv2 as (Hr & k & -> & Hvk & Hp).
      apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Ek & <- & HAk & HNk & <- & HOk).
      apply one_child; [apply (IHk 0 k eq_refl); by rewrite Ek| | | |done].
      + intros L Hin. rewrite Ek in Hin. destruct Hin as [Hn|Hn].
        * left. simpl. set_solver.
        * destruct Hn as [Hn|[Hn|[Hn|[Hn|[Hn|Hn]]]]]; simpl in Hn.
          -- right; by left.
          -- right; right; by left.
          -- apply cenv_names_insert in Hn as [Hn|[Hn|Hn]].
             ++ left. simpl. set_solver.
             ++ simpl in Hn. apply elem_of_list_singleton in Hn. discriminate.
             ++ right; right; right; by left.
          -- destruct (optrel_start_occ _ _ _ _ _ HAk Hn) as [->|Hn'].
             ++ left. simpl. set_solver.
             ++ right; do 3 right; by left.
          -- apply atom_locset in Hn as (y & Hy & <-). apply HNk in Hy as [Hy|(π & _ & ->)].
             ++ right; do 4 right; left. apply atom_locset. by exists y.
             ++ left. simpl. set_solver.
          -- right; do 5 right. done.
      + intros L H. rewrite Ek. simpl in *. eapply OutOcc_proper; [|exact H]. by symmetry.
      + intros L H. by rewrite Ek.
    - (* T-LetLoc-Advance-Tags *)
      destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l & l' & K & e & t & Ω' & ->).
      pose proof Hv as Hv2. apply adequacy_Tags in Hv2 as (Hr & k & -> & Hvk & Hp).
      apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Ek & <- & HAk & HNk & <- & HOk).
      destruct Hr as (_ & _ & _ & _ & Hroot & _).
      apply one_child; [apply (IHk 0 k eq_refl); by rewrite Ek| | | |].
      + intros L Hin. rewrite Ek in Hin. destruct Hin as [Hn|Hn].
        * left. simpl. set_solver.
        * destruct Hn as [Hn|[Hn|[Hn|[Hn|[Hn|Hn]]]]]; simpl in Hn.
          -- right; by left.
          -- right; right; by left.
          -- apply cenv_names_insert in Hn as [Hn|[Hn|Hn]].
             ++ left. simpl. set_solver.
             ++ left. simpl. set_solver.
             ++ right; right; right; by left.
          -- destruct (optrel_desc_occ _ _ _ _ _ _ HAk Hn) as [->|Hn'].
             ++ left. simpl. set_solver.
             ++ right; do 3 right; by left.
          -- apply atom_locset in Hn as (y & Hy & <-). apply HNk in Hy as [[Hy|(q & _ & ->)] _].
             ++ right; do 4 right; left. apply atom_locset. by exists y.
             ++ left. simpl. set_solver.
          -- right; do 5 right. done.
      + intros L H. rewrite Ek. simpl in *. eapply OutOcc_proper; [|exact H]. by symmetry.
      + intros L H. by rewrite Ek.
      + intros L HL. simpl in HL. subst L. destruct (chainroot_atoms _ _ _ Hroot) as [Ha|Ha]; simpl in Ha.
        * left. simpl. rewrite Ha. set_solver.
        * right; right; right; by left.
    - (* T-LetLoc-Advance-Field *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & l' & K & jj & t0 & e & t & Ω' & ->).
      pose proof Hv as Hv2. apply adequacy_Field in Hv2 as (Hr & k & -> & Hvk & Hp).
      apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Ek & <- & HAk & <- & <- & HOk).
      apply one_child; [apply (IHk 0 k eq_refl); by rewrite Ek| | | |done].
      + intros L Hin. rewrite Ek in Hin. destruct Hin as [Hn|Hn].
        * left. simpl. set_solver.
        * destruct Hn as [Hn|[Hn|[Hn|[Hn|[Hn|Hn]]]]]; simpl in Hn.
          -- right; by left.
          -- right; right; by left.
          -- apply cenv_names_insert in Hn as [Hn|[Hn|Hn]].
             ++ left. simpl. set_solver.
             ++ left. simpl. set_solver.
             ++ right; right; right; by left.
          -- destruct (optrel_point_occ _ _ _ _ _ _ HAk Hn) as [->|Hn'].
             ++ left. simpl. set_solver.
             ++ right; do 3 right; by left.
          -- apply atom_locset in Hn as (y & Hy & <-). apply elem_of_union in Hy as [Hy|Hy%elem_of_singleton].
             ++ right; do 4 right; left. apply atom_locset. by exists y.
             ++ subst y. left. simpl. set_solver.
          -- right; do 5 right. done.
      + intros L H. rewrite Ek. simpl in *. eapply OutOcc_proper; [|exact H]. by symmetry.
      + intros L H. by rewrite Ek.
    - (* T-LetLoc-After *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & t' & e & t & Ω' & ->).
      pose proof Hv as Hv2. apply adequacy_After in Hv2 as (Hr & k & -> & Hvk & Hp).
      apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Ek & <- & HAk & HNk & <- & HOk).
      apply one_child; [apply (IHk 0 k eq_refl); by rewrite Ek| | | |done].
      + intros L Hin. rewrite Ek in Hin. destruct Hin as [Hn|Hn].
        * left. simpl. set_solver.
        * destruct Hn as [Hn|[Hn|[Hn|[Hn|[Hn|Hn]]]]]; simpl in Hn.
          -- right; by left.
          -- right; right; by left.
          -- apply cenv_names_insert in Hn as [Hn|[Hn|Hn]].
             ++ left. simpl. set_solver.
             ++ left. simpl. set_solver.
             ++ right; right; right; by left.
          -- destruct (optrel_desc_occ _ _ _ _ _ _ HAk Hn) as [->|Hn'].
             ++ left. simpl. set_solver.
             ++ right; do 3 right; by left.
          -- apply atom_locset in Hn as (y & Hy & <-). apply HNk in Hy as [Hy|(q & _ & ->)].
             ++ right; do 4 right; left. apply atom_locset. by exists y.
             ++ left. simpl. set_solver.
          -- right; do 5 right. done.
      + intros L H. rewrite Ek. simpl in *. eapply OutOcc_proper; [|exact H]. by symmetry.
      + intros L H. by rewrite Ek.
    - (* T-LetRegion *)
      destruct Hs as (A2 & U2 & Θ & G & A & N & U & R & τa & e & t & Ω' & ->).
      pose proof Hv as Hv2. apply adequacy_LetRegion in Hv2 as (Hr & k & -> & Hvk & Hp).
      apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Ek & <- & HAk & <- & <- & (HO1 & HO2 & HO3)).
      destruct (IHk 0 k eq_refl ltac:(by rewrite Ek)) as (Ho & _ & _). rewrite Ek in Ho. simpl in Ho.
      destruct Ω' as [A' N' U']. destruct Hr as (_ & _ & _ & _ & _ & HA' & HU').
      assert (Ci : ∀ L, JIn (tconcl k) L → JIn (JExp (MkEJ Θ G (MkAlCtx A N U) (ELetRegion R τa e) t (MkAlCtx A' N' U'))) L).
      { intros L Hin. rewrite Ek in Hin. destruct Hin as [Hn|Hn].
        - left. simpl. set_solver.
        - destruct Hn as [Hn|[Hn|[Hn|[Hn|[Hn|Hn]]]]]; simpl in Hn; right.
          + by left.
          + right; by left.
          + right; right; by left.
          + do 3 right; left. by eapply optrel_insert_occ.
          + do 4 right; by left.
          + by do 5 right. }
      apply one_child; [apply (IHk 0 k eq_refl); by rewrite Ek|exact Ci| | |].
      + intros L [H|[H|H]]; rewrite Ek; simpl in *.
        * left. apply (AEnvOcc_proper _ _ _ (symmetry HO1)). apply (AEnvOcc_proper _ _ _ HA') in H.
          by eapply AEnvOcc_delete_sub.
        * right; left. by rewrite HO2.
        * right; right. rewrite HO3. rewrite HU' in H. apply atom_locset in H as (y & Hy & <-).
          apply elem_of_filter in Hy as [_ Hy]. apply atom_locset. by exists y.
      + intros L H. by rewrite Ek.
      + intros L [H|H]; apply Ci; rewrite Ek; apply Ho.
        * left. by apply (AEnvOcc_proper _ _ _ (symmetry HO1)).
        * right; right. by rewrite HO3.
    - destruct Hs as (Nb & Θ & fd & ->). done.
    - destruct Hs as (R & L & Θ & P & t & Ω' & ->). done.
  Qed.

  (** lem:output-atoms, at the expression judgment, with the source's
      hypotheses ([⊢data] is not read by the proof). *)
  Theorem lem_output_atoms t Θ G Ω e τ̂ Ω' :
    WfDecl DD → TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ̂ Ω') →
    ∀ L, OutOcc Ω' (NAtom L) → NAtom L ∈ expr_names e ∨ StaticOcc G Ω (NAtom L).
  Proof.
    intros _ Hv Hcc Hc L H. destruct (tree_atoms t Hv Hcc ltac:(by rewrite Hc)) as (Ho & _ & _).
    specialize (Ho L). rewrite Hc in Ho. by apply Ho.
  Qed.

  (** The same at T-Pattern's clause judgment (the mutual half). *)
  Theorem lem_output_atoms_pat t Θ s G Ω p τ̂ Ω' :
    WfDecl DD → TValid DD FD t → ClauseComplete t → tconcl t = JPat (MkPJ Θ s G Ω p τ̂ Ω') →
    ∀ L, OutOcc Ω' (NAtom L) → NAtom L ∈ pat_names p ∨ StaticOcc G Ω (NAtom L) ∨ NAtom L ∈ lty_names s.
  Proof.
    intros _ Hv Hcc Hc L H. destruct (tree_atoms t Hv Hcc ltac:(by rewrite Hc)) as (Ho & _ & _).
    specialize (Ho L). rewrite Hc in Ho. by apply Ho.
  Qed.

  (** The result annotation's atom. *)
  Theorem result_atoms t Θ G Ω e τ̂ Ω' :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ̂ Ω') →
    ∀ L, NAtom L ∈ lty_names τ̂ → NAtom L ∈ expr_names e ∨ StaticOcc G Ω (NAtom L).
  Proof.
    intros Hv Hcc Hc L H. destruct (tree_atoms t Hv Hcc ltac:(by rewrite Hc)) as (_ & Hr & _).
    specialize (Hr L). rewrite Hc in Hr. by apply Hr.
  Qed.

  (** The root rule's own instance data. *)
  Theorem rule_atoms lab ks Θ G Ω e τ̂ Ω' :
    TValid DD FD (RNode lab ks) → ClauseComplete (RNode lab ks) → lconcl lab = JExp (MkEJ Θ G Ω e τ̂ Ω') →
    ∀ L, RuleOcc (lrule lab) L → NAtom L ∈ expr_names e ∨ StaticOcc G Ω (NAtom L).
  Proof.
    intros Hv Hcc Hc L H. destruct (tree_atoms _ Hv Hcc ltac:(by unfold tconcl; simpl; rewrite Hc)) as (_ & _ & Hs).
    specialize (Hs [] lab L eq_refl ltac:(by do 3 right)). unfold tconcl in Hs. simpl in Hs. by rewrite Hc in Hs.
  Qed.

  (** Every node of the derivation: its inputs, subject, result, outputs
      and rule data name only atoms the root carries. *)
  Theorem support_atoms t Θ G Ω e τ̂ Ω' :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ̂ Ω') →
    ∀ p lab L, label_at t p = Some lab → LabelOcc lab L → NAtom L ∈ expr_names e ∨ StaticOcc G Ω (NAtom L).
  Proof.
    intros Hv Hcc Hc p lab L Hl H. destruct (tree_atoms t Hv Hcc ltac:(by rewrite Hc)) as (_ & _ & Hs).
    specialize (Hs p lab L Hl H). by rewrite Hc in Hs.
  Qed.
End atoms.
