(** * Region typing environments and allocation environments: facts

    def:region-typing-environment-order (reflexivity, transitivity,
    agreement, fresh insertion) and def:aenv-core: the equivalences of
    families, states and environments; the observation, its domain and
    functionality, agreement; the five operations (where they are defined,
    what they change and what they leave alone); the preservation of the two
    formation conditions; and the congruence of all of these under the
    equivalences. No result here assumes [⊢data] or name uniqueness. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide Envs.

(** ** Extension of region typing environments *)

Lemma ThetaExt_refl Θ : ThetaExt Θ Θ.
Proof. by intros R τ. Qed.

Lemma ThetaExt_trans Θ1 Θ2 Θ3 : ThetaExt Θ1 Θ2 → ThetaExt Θ2 Θ3 → ThetaExt Θ1 Θ3.
Proof. intros H12 H23 R τ H. by apply H23, H12. Qed.

(** Extension is std++'s map inclusion. *)
Lemma ThetaExt_iff_subseteq Θ Θ' : ThetaExt Θ Θ' ↔ Θ ⊆ Θ'.
Proof. rewrite map_subseteq_spec. done. Qed.

(** [dom Θ ⊆ dom Θ'], and [Θ'] agrees at every old binding. *)
Lemma ThetaExt_dom Θ Θ' R : ThetaExt Θ Θ' → is_Some (Θ !! R) → is_Some (Θ' !! R).
Proof. intros H [τ Hτ]. exists τ. by apply H. Qed.

(** Inserting a region not yet bound extends [Θ]. *)
Lemma ThetaExt_insert_fresh Θ R τ : Θ !! R = None → ThetaExt Θ (<[R := τ]> Θ).
Proof. intros Hn R' τ' H. rewrite lookup_insert_ne; [done|]. intros ->. congruence. Qed.

(** ** Equivalences *)

#[global] Instance FamEq_equiv : Equivalence FamEq.
Proof.
  split.
  - by intros f π.
  - intros f g H π. by rewrite H.
  - intros f g h H1 H2 π. by rewrite H1, H2.
Qed.

#[global] Instance AStateEq_equiv : Equivalence AStateEq.
Proof.
  split.
  - intros [|f]; [done|by intros π].
  - intros [|f] [|g]; simpl; try done; intros H; by symmetry.
  - intros [|f] [|g] [|h]; simpl; try done; intros H1 H2; by etrans.
Qed.

Lemma opt_rel_equiv {X} (Rel : X → X → Prop) : Equivalence Rel → Equivalence (opt_rel Rel).
Proof.
  intros [Hr Hs Ht]. split.
  - intros [x|]; [apply Hr|done].
  - intros [x|] [y|]; simpl; try done; apply Hs.
  - intros [x|] [y|] [z|]; simpl; try done; apply Ht.
Qed.

#[global] Instance AEnvEq_equiv : Equivalence AEnvEq.
Proof.
  pose proof (opt_rel_equiv AStateEq _) as [Hr Hs Ht]. split.
  - intros A R. apply Hr.
  - intros A1 A2 H R. apply Hs, H.
  - intros A1 A2 A3 H1 H2 R. eapply Ht; [apply H1|apply H2].
Qed.

(** Leibniz-equal environments are equivalent; the converse is not claimed
    (it would identify functions). *)
Lemma AEnvEq_of_eq A1 A2 : A1 = A2 → AEnvEq A1 A2.
Proof. intros ->. reflexivity. Qed.

(** The three states stay distinct: a started family, even an empty one, is
    not [φ], and a present entry is not a missing one. *)
Lemma AStateEq_started_unstarted f : ¬ AStateEq (Started f) Unstarted.
Proof. intros H. exact H. Qed.

Lemma opt_rel_none_some {X} (Rel : X → X → Prop) x : ¬ opt_rel Rel None (Some x).
Proof. intros H. exact H. Qed.

(** Equivalent environments have the same domain, the same unstarted
    regions, and pointwise-equal families. *)
Lemma AEnvEq_dom A1 A2 R : AEnvEq A1 A2 → is_Some (A1 !! R) ↔ is_Some (A2 !! R).
Proof.
  intros H. specialize (H R).
  destruct (A1 !! R), (A2 !! R); simpl in H; try done; split; intros; by eexists.
Qed.

Lemma AEnvEq_dom_eq A1 A2 : AEnvEq A1 A2 → dom A1 = dom A2.
Proof. intros H. apply set_eq. intros R. rewrite !elem_of_dom. by apply AEnvEq_dom. Qed.

Lemma AEnvEq_unstarted A1 A2 R : AEnvEq A1 A2 → A1 !! R = Some Unstarted ↔ A2 !! R = Some Unstarted.
Proof.
  intros H. specialize (H R). destruct (A1 !! R) as [[|f]|], (A2 !! R) as [[|g]|]; simpl in H; done.
Qed.

Lemma AEnvEq_started A1 A2 R f :
  AEnvEq A1 A2 → A1 !! R = Some (Started f) → ∃ g, A2 !! R = Some (Started g) ∧ FamEq f g.
Proof.
  intros H Hf. specialize (H R). rewrite Hf in H.
  destruct (A2 !! R) as [[|g]|]; simpl in H; try done. by exists g.
Qed.

Lemma AEnvEq_insert A1 A2 R s1 s2 :
  AEnvEq A1 A2 → AStateEq s1 s2 → AEnvEq (<[R := s1]> A1) (<[R := s2]> A2).
Proof.
  intros H Hs R'. destruct (decide (R' = R)) as [->|Hne]; [by rewrite !lookup_insert|].
  rewrite !lookup_insert_ne by done. apply H.
Qed.

Lemma AEnvEq_delete A1 A2 R : AEnvEq A1 A2 → AEnvEq (delete R A1) (delete R A2).
Proof.
  intros H R'. destruct (decide (R' = R)) as [->|Hne]; [by rewrite !lookup_delete|].
  rewrite !lookup_delete_ne by done. apply H.
Qed.

Section aenv.
  Context {DD : Decls} {Θ : Theta}.

  (** ** The observation *)

  Lemma Observe_functional A R π o1 o2 : Observe DD Θ A R π o1 → Observe DD Θ A R π o2 → o1 = o2.
  Proof.
    intros (τ1 & H1 & _ & [[Hu1 ->]|(f1 & L1 & Hs1 & Hf1 & ->)])
           (τ2 & H2 & _ & [[Hu2 ->]|(f2 & L2 & Hs2 & Hf2 & ->)]); congruence.
  Qed.

  (** The observation answers only at [Positions(A)]. *)
  Lemma Observe_dom A R π o : Observe DD Θ A R π o → APositions DD Θ A (MkPos R π).
  Proof.
    intros (τR & HΘ & Hp & [[Ha _]|(f & L & Ha & _)]); unfold APositions; simpl;
      (split; [rewrite Ha; by eexists|]); eauto.
  Qed.

  Lemma Observe_phi_iff A R π :
    Observe DD Θ A R π OPhi ↔ A !! R = Some Unstarted ∧ ∃ τR, Θ !! R = Some τR ∧ PathOf DD τR π.
  Proof.
    split.
    - intros (τR & HΘ & Hp & [[Ha _]|(f & L & _ & _ & ?)]); [eauto|done].
    - intros [Ha (τR & HΘ & Hp)]. exists τR. split_and!; [done|done|]. by left.
  Qed.

  Lemma Observe_loc_iff A R π l :
    Observe DD Θ A R π (OLoc l) ↔
    ∃ τR f L, Θ !! R = Some τR ∧ PathOf DD τR π ∧ A !! R = Some (Started f) ∧
      f π = Some L ∧ l = MkLoc L (MkPos R π).
  Proof.
    split.
    - intros (τR & HΘ & Hp & [[_ ?]|(f & L & Ha & Hf & [= ->])]); [done|]. eauto 10.
    - intros (τR & f & L & HΘ & Hp & Ha & Hf & ->). exists τR. split_and!; [done|done|]. right. eauto.
  Qed.

  (** Undefined at a region with no entry, and at a path not of [τ_R] (in
      particular at an entry of a raw family off those paths): the third
      state is not [φ]. *)
  Lemma Observe_no_entry A R π o : A !! R = None → ¬ Observe DD Θ A R π o.
  Proof. intros Ha (τR & _ & _ & [[Ha' _]|(f & L & Ha' & _)]); congruence. Qed.

  Lemma Observe_not_path A R π o τR : Θ !! R = Some τR → ¬ PathOf DD τR π → ¬ Observe DD Θ A R π o.
  Proof. intros HΘ Hn (τR' & HΘ' & Hp & _). rewrite HΘ in HΘ'. injection HΘ' as <-. done. Qed.

  (** At a total family, every position of [A] is observed. *)
  Lemma Observe_total A R π :
    AOfSort DD Θ A → APositions DD Θ A (MkPos R π) → ∃ o, Observe DD Θ A R π o.
  Proof.
    intros Hsort [[ap Ha] (τR & HΘ & Hp)]. simpl in *. destruct ap as [|f].
    - exists OPhi. apply Observe_phi_iff. eauto.
    - destruct (Hsort R f Ha) as (τR' & HΘ' & Htot). rewrite HΘ in HΘ'. injection HΘ' as <-.
      destruct (proj2 (Htot π) Hp) as [L HL]. exists (OLoc (MkLoc L (MkPos R π))).
      apply Observe_loc_iff. eauto 10.
  Qed.

  (** Agreement asks both observations to be defined and equal; it holds at
      a position both read as [φ], and never where either is undefined. *)
  Lemma ObsAgree_iff A1 A2 R π :
    ObsAgree DD Θ A1 A2 R π ↔
    ∃ o1 o2, Observe DD Θ A1 R π o1 ∧ Observe DD Θ A2 R π o2 ∧ o1 = o2.
  Proof. split; [intros (o & H1 & H2); eauto|intros (o1 & o2 & H1 & H2 & ->); by exists o2]. Qed.

  Lemma ObsAgree_undefined_l A1 A2 R π : (∀ o, ¬ Observe DD Θ A1 R π o) → ¬ ObsAgree DD Θ A1 A2 R π.
  Proof. intros Hn (o & H1 & _). by apply (Hn o). Qed.

  Lemma ObsAgree_undefined_r A1 A2 R π : (∀ o, ¬ Observe DD Θ A2 R π o) → ¬ ObsAgree DD Θ A1 A2 R π.
  Proof. intros Hn (o & _ & H2). by apply (Hn o). Qed.

  Lemma ObsAgree_phi A1 A2 R π τR :
    A1 !! R = Some Unstarted → A2 !! R = Some Unstarted → Θ !! R = Some τR → PathOf DD τR π →
    ObsAgree DD Θ A1 A2 R π.
  Proof. intros H1 H2 HΘ Hp. exists OPhi. split; apply Observe_phi_iff; eauto. Qed.

  (** Observations read only the entry at their region. *)
  Lemma Observe_same_entry A A' R π o :
    A' !! R = A !! R → Observe DD Θ A' R π o ↔ Observe DD Θ A R π o.
  Proof. intros Heq. unfold Observe. by rewrite Heq. Qed.

  (** ** The computed observation

      Exact for arbitrary declarations: [observe_spec] as first stated
      (CORRESPONDENCE-HISTORY.md#milestone-3) assumed name uniqueness,
      which the exact decision of [paths(τ_R)] removes. *)

  Lemma observe_spec A R π o : observe DD Θ A R π = Some o ↔ Observe DD Θ A R π o.
  Proof.
    unfold observe. split.
    - destruct (Θ !! R) as [τR|] eqn:HΘ; [|done]. simpl.
      destruct (decide (PathOf DD τR π)) as [Hp|]; [|done].
      destruct (A !! R) as [[|f]|] eqn:Ha; [| |done].
      + intros [= <-]. apply Observe_phi_iff. eauto.
      + destruct (f π) as [L|] eqn:Hf; [|done]. intros [= <-]. apply Observe_loc_iff. eauto 10.
    - intros (τR & HΘ & Hp & H). rewrite HΘ. simpl. rewrite decide_True by done.
      destruct H as [[-> ->]|(f & L & -> & Hf & ->)]; [done|]. by rewrite Hf.
  Qed.

  Lemma observe_complete A R π o : Observe DD Θ A R π o → observe DD Θ A R π = Some o.
  Proof. apply observe_spec. Qed.

  Lemma observe_None A R π : observe DD Θ A R π = None ↔ ∀ o, ¬ Observe DD Θ A R π o.
  Proof.
    split.
    - intros H o Ho. apply observe_spec in Ho. congruence.
    - intros H. destruct (observe DD Θ A R π) as [o|] eqn:E; [|done]. apply observe_spec in E. by destruct (H o).
  Qed.

  (** ** Congruence of the observation, agreement, positions and formation *)

  Lemma Observe_proper_1 A1 A2 R π o : AEnvEq A1 A2 → Observe DD Θ A1 R π o → Observe DD Θ A2 R π o.
  Proof.
    intros Heq (τR & HΘ & Hp & H). exists τR. split_and!; [done|done|].
    destruct H as [[Ha ->]|(f & L & Ha & Hf & ->)].
    - left. split; [by apply (AEnvEq_unstarted A1)|done].
    - right. destruct (AEnvEq_started A1 A2 R f Heq Ha) as (g & Hg & Hfg).
      exists g, L. split_and!; [done|by rewrite <-Hfg|done].
  Qed.

  (** Equivalent environments make the same observations, so the same ones
      are defined. *)
  Lemma Observe_proper A1 A2 R π o : AEnvEq A1 A2 → Observe DD Θ A1 R π o ↔ Observe DD Θ A2 R π o.
  Proof. intros H. split; apply Observe_proper_1; [done|by symmetry]. Qed.

  Lemma observe_proper A1 A2 R π : AEnvEq A1 A2 → observe DD Θ A1 R π = observe DD Θ A2 R π.
  Proof.
    intros H. destruct (observe DD Θ A1 R π) as [o|] eqn:E1.
    - symmetry. apply observe_spec. apply observe_spec in E1. by apply (Observe_proper A1).
    - symmetry. apply observe_None. intros o Ho. apply (Observe_proper A1 A2) in Ho; [|done].
      apply observe_spec in Ho. congruence.
  Qed.

  Lemma ObsAgree_proper A1 A1' A2 A2' R π :
    AEnvEq A1 A1' → AEnvEq A2 A2' → ObsAgree DD Θ A1 A2 R π ↔ ObsAgree DD Θ A1' A2' R π.
  Proof.
    intros H1 H2. unfold ObsAgree.
    split; intros (o & Ho1 & Ho2); exists o; split.
    - by apply (Observe_proper A1).
    - by apply (Observe_proper A2).
    - by apply (Observe_proper A1 A1').
    - by apply (Observe_proper A2 A2').
  Qed.

  Lemma APositions_proper A1 A2 ρ : AEnvEq A1 A2 → APositions DD Θ A1 ρ ↔ APositions DD Θ A2 ρ.
  Proof. intros H. unfold APositions. by rewrite (AEnvEq_dom A1 A2). Qed.

  Lemma AShape_proper A1 A2 : AEnvEq A1 A2 → AShape DD Θ A1 ↔ AShape DD Θ A2.
  Proof.
    intros Heq. split; intros Hs R f Ha.
    - destruct (AEnvEq_started A2 A1 R f (symmetry Heq) Ha) as (g & Hg & Hfg).
      destruct (Hs R g Hg) as (τR & HΘ & Hk). exists τR. split; [done|].
      intros π L Hf. apply (Hk π L). by rewrite <-Hfg.
    - destruct (AEnvEq_started A1 A2 R f Heq Ha) as (g & Hg & Hfg).
      destruct (Hs R g Hg) as (τR & HΘ & Hk). exists τR. split; [done|].
      intros π L Hf. apply (Hk π L). by rewrite <-Hfg.
  Qed.

  Lemma AOfSort_proper A1 A2 : AEnvEq A1 A2 → AOfSort DD Θ A1 ↔ AOfSort DD Θ A2.
  Proof.
    intros Heq. split; intros Hs R f Ha.
    - destruct (AEnvEq_started A2 A1 R f (symmetry Heq) Ha) as (g & Hg & Hfg).
      destruct (Hs R g Hg) as (τR & HΘ & Ht). exists τR. split; [done|].
      intros π. rewrite <-Ht. by rewrite Hfg.
    - destruct (AEnvEq_started A1 A2 R f Heq Ha) as (g & Hg & Hfg).
      destruct (Hs R g Hg) as (τR & HΘ & Ht). exists τR. split; [done|].
      intros π. rewrite <-Ht. by rewrite Hfg.
  Qed.

  (** Totality implies the shape. *)
  Lemma AOfSort_AShape A : AOfSort DD Θ A → AShape DD Θ A.
  Proof.
    intros Hs R f Ha. destruct (Hs R f Ha) as (τR & HΘ & Ht). exists τR. split; [done|].
    intros π L Hf. apply Ht. by eexists.
  Qed.

  (** Observations alone do not determine a raw environment: an entry of a
      family off [paths(τ_R)] is never observed, so two environments that
      differ only there agree everywhere yet are not [AEnvEq]. Under
      [AShape] they are. *)
  Lemma AEnvEq_of_observe A1 A2 :
    AShape DD Θ A1 → AShape DD Θ A2 →
    (∀ R, is_Some (A1 !! R) ↔ is_Some (A2 !! R)) →
    (∀ R, A1 !! R = Some Unstarted ↔ A2 !! R = Some Unstarted) →
    (∀ R π o, Observe DD Θ A1 R π o ↔ Observe DD Θ A2 R π o) →
    AEnvEq A1 A2.
  Proof.
    intros Hs1 Hs2 Hdom Hun Hobs R.
    destruct (A1 !! R) as [[|f]|] eqn:E1, (A2 !! R) as [[|g]|] eqn:E2; simpl; try done;
      try (apply Hun in E1; congruence); try (apply Hun in E2; congruence);
      try (assert (is_Some (A2 !! R)) as [? ?] by (apply Hdom; by eexists); congruence);
      try (assert (is_Some (A1 !! R)) as [? ?] by (apply Hdom; by eexists); congruence).
    destruct (Hs1 R f E1) as (τR & HΘ & Hk1). destruct (Hs2 R g E2) as (τR' & HΘ' & Hk2).
    rewrite HΘ in HΘ'. injection HΘ' as <-. intros π.
    destruct (f π) as [L|] eqn:Ef, (g π) as [L'|] eqn:Eg; try done.
    - assert (Observe DD Θ A1 R π (OLoc (MkLoc L (MkPos R π)))) as Ho
        by (apply Observe_loc_iff; exists τR, f, L; eauto 10).
      apply Hobs, Observe_loc_iff in Ho as (? & g' & L0 & _ & _ & Hg' & Hg0 & [= ->]).
      rewrite E2 in Hg'. injection Hg' as <-. congruence.
    - assert (Observe DD Θ A1 R π (OLoc (MkLoc L (MkPos R π)))) as Ho
        by (apply Observe_loc_iff; exists τR, f, L; eauto 10).
      apply Hobs, Observe_loc_iff in Ho as (? & g' & L0 & _ & _ & Hg' & Hg0 & _).
      rewrite E2 in Hg'. injection Hg' as <-. congruence.
    - assert (Observe DD Θ A2 R π (OLoc (MkLoc L' (MkPos R π)))) as Ho
        by (apply Observe_loc_iff; exists τR, g, L'; eauto 10).
      apply Hobs, Observe_loc_iff in Ho as (? & f' & L0 & _ & _ & Hf' & Hf0 & _).
      rewrite E1 in Hf'. injection Hf' as <-. congruence.
  Qed.
End aenv.

Section ops.
  Context {DD : Decls} {Θ : Theta}.

  (** ** Families under the operations *)

  Lemma fam_const_Some τ L π L' : fam_const DD τ L π = Some L' ↔ L' = L ∧ PathOf DD τ π.
  Proof. unfold fam_const. destruct (decide (PathOf DD τ π)); split; naive_solver. Qed.

  Lemma fam_const_is_Some τ L π : is_Some (fam_const DD τ L π) ↔ PathOf DD τ π.
  Proof. unfold fam_const. destruct (decide (PathOf DD τ π)); split; try done; by intros []. Qed.

  Lemma fam_point_at f π L : fam_point f π L π = Some L.
  Proof. unfold fam_point. by rewrite decide_True. Qed.

  Lemma fam_point_ne f π L π' : π' ≠ π → fam_point f π L π' = f π'.
  Proof. intros Hne. unfold fam_point. by rewrite decide_False. Qed.

  Lemma fam_desc_in τR π L f π' : Desc DD τR π π' → fam_desc DD τR π L f π' = Some L.
  Proof. intros Hd. unfold fam_desc. by rewrite decide_True. Qed.

  Lemma fam_desc_out τR π L f π' : ¬ Desc DD τR π π' → fam_desc DD τR π L f π' = f π'.
  Proof. intros Hd. unfold fam_desc. by rewrite decide_False. Qed.

  Lemma fam_point_proper f g π L : FamEq f g → FamEq (fam_point f π L) (fam_point g π L).
  Proof. intros H π'. unfold fam_point. by destruct (decide (π' = π)). Qed.

  Lemma fam_desc_proper τR π L f g : FamEq f g → FamEq (fam_desc DD τR π L f) (fam_desc DD τR π L g).
  Proof. intros H π'. unfold fam_desc. by destruct (decide (Desc DD τR π π')). Qed.

  (** [Desc(R, π)] contains [π] itself ... *)
  Lemma Desc_self τR π τ : TypeAt DD τR π τ → Desc DD τR π π.
  Proof. intros Ht. exists τ, []. split_and!; [done|constructor|by rewrite app_nil_r]. Qed.

  (** ... and only paths of [τ_R]. *)
  Lemma Desc_PathOf τR π π' : Desc DD τR π π' → PathOf DD τR π'.
  Proof. intros (τ & πc & Ht & Hp & ->). by eapply PathOf_app. Qed.

  (** ** 1. Region insertion *)

  Lemma a_insert_Some A R A' : a_insert A R = Some A' ↔ A !! R = None ∧ A' = <[R := Unstarted]> A.
  Proof.
    unfold a_insert. destruct (A !! R) eqn:Ha; split; try done.
    - by intros [? _].
    - by intros [= <-].
    - by intros [_ ->].
  Qed.

  Lemma a_insert_None A R : a_insert A R = None ↔ is_Some (A !! R).
  Proof. unfold a_insert. destruct (A !! R); split; try done; intros H; first [by eexists|by destruct H]. Qed.

  Lemma a_insert_proper A1 A2 R : AEnvEq A1 A2 → opt_rel AEnvEq (a_insert A1 R) (a_insert A2 R).
  Proof.
    intros H. unfold a_insert. pose proof (H R) as HR.
    destruct (A1 !! R), (A2 !! R); simpl in HR; try done. simpl. by apply AEnvEq_insert.
  Qed.

  Lemma a_insert_observe A R A' π o :
    a_insert A R = Some A' →
    Observe DD Θ A' R π o ↔ o = OPhi ∧ ∃ τR, Θ !! R = Some τR ∧ PathOf DD τR π.
  Proof.
    intros [_ ->]%a_insert_Some. split.
    - intros H. pose proof H as (τR & HΘ & Hp & _).
      assert (o = OPhi) as ->.
      { eapply Observe_functional; [done|]. apply Observe_phi_iff. rewrite lookup_insert. eauto. }
      eauto.
    - intros [-> HR]. apply Observe_phi_iff. by rewrite lookup_insert.
  Qed.

  Lemma a_insert_other A R A' R' π o :
    a_insert A R = Some A' → R' ≠ R → Observe DD Θ A' R' π o ↔ Observe DD Θ A R' π o.
  Proof. intros [_ ->]%a_insert_Some Hne. apply Observe_same_entry. by rewrite lookup_insert_ne. Qed.

  (** ** 2. Region removal *)

  Lemma a_remove_proper A1 A2 R : AEnvEq A1 A2 → AEnvEq (a_remove A1 R) (a_remove A2 R).
  Proof. apply AEnvEq_delete. Qed.

  Lemma a_remove_observe A R π o : ¬ Observe DD Θ (a_remove A R) R π o.
  Proof. apply Observe_no_entry. unfold a_remove. apply lookup_delete. Qed.

  Lemma a_remove_other A R R' π o :
    R' ≠ R → Observe DD Θ (a_remove A R) R' π o ↔ Observe DD Θ A R' π o.
  Proof. intros Hne. apply Observe_same_entry. unfold a_remove. by rewrite lookup_delete_ne. Qed.

  (** ** 3. Start

      Defined at every region of [dom Θ], for arbitrary declarations: the
      first [a_start_spec] (CORRESPONDENCE-HISTORY.md#milestone-3) assumed
      [⊢data] to build a finite constant family. *)

  Lemma a_start_Some A R L A' :
    a_start DD Θ A R L = Some A' ↔
    ∃ τR, Θ !! R = Some τR ∧ A' = <[R := Started (fam_const DD τR L)]> A.
  Proof.
    unfold a_start. destruct (Θ !! R) as [τR|]; simpl; split.
    - intros [= <-]. by exists τR.
    - by intros (τR' & [= <-] & ->).
    - done.
    - by intros (? & ? & _).
  Qed.

  Lemma a_start_proper A1 A2 R L :
    AEnvEq A1 A2 → opt_rel AEnvEq (a_start DD Θ A1 R L) (a_start DD Θ A2 R L).
  Proof. intros H. unfold a_start. destruct (Θ !! R); simpl; try done. by apply AEnvEq_insert. Qed.

  (** After a start, every path of [τ_R] observes the started atom there. *)
  Lemma a_start_observe A R L A' π o :
    a_start DD Θ A R L = Some A' →
    Observe DD Θ A' R π o ↔
      (∃ τR, Θ !! R = Some τR ∧ PathOf DD τR π) ∧ o = OLoc (MkLoc L (MkPos R π)).
  Proof.
    intros (τR & HΘ & ->)%a_start_Some. split.
    - intros (τR' & HΘ' & Hp & [[Ha _]|(f & L' & Ha & Hf & ->)]);
        rewrite lookup_insert in Ha; [done|]. injection Ha as <-.
      apply fam_const_Some in Hf as [-> _]. eauto.
    - intros [(τR' & HΘ' & Hp) ->]. rewrite HΘ in HΘ'. injection HΘ' as <-.
      apply Observe_loc_iff. exists τR, (fam_const DD τR L), L. split_and!; try done.
      + by rewrite lookup_insert.
      + by apply fam_const_Some.
  Qed.

  Lemma a_start_other A R L A' R' π o :
    a_start DD Θ A R L = Some A' → R' ≠ R → Observe DD Θ A' R' π o ↔ Observe DD Θ A R' π o.
  Proof. intros (τR & _ & ->)%a_start_Some Hne. apply Observe_same_entry. by rewrite lookup_insert_ne. Qed.

  (** ** 4. Point update

      The first [a_point_spec] (CORRESPONDENCE-HISTORY.md#milestone-3)
      assumed name uniqueness; the exact decision of [paths(τ_R)] removes
      it. *)

  Lemma a_point_Some A R π L A' :
    a_point DD Θ A R π L = Some A' ↔
    ∃ τR f, Θ !! R = Some τR ∧ PathOf DD τR π ∧ A !! R = Some (Started f) ∧
      A' = <[R := Started (fam_point f π L)]> A.
  Proof.
    unfold a_point. split.
    - destruct (Θ !! R) as [τR|] eqn:HΘ; [|done]. simpl.
      destruct (decide (PathOf DD τR π)) as [Hp|]; [|done].
      destruct (A !! R) as [[|f]|] eqn:Ha; [done| |done]. intros [= <-]. eauto 10.
    - intros (τR & f & HΘ & Hp & Ha & ->). rewrite HΘ. simpl. rewrite decide_True by done. by rewrite Ha.
  Qed.

  (** Undefined at [φ], and at a region with no entry: no update turns an
      unstarted region into a started one. *)
  Lemma a_point_unstarted A R π L : A !! R = Some Unstarted → a_point DD Θ A R π L = None.
  Proof.
    intros Ha. destruct (a_point DD Θ A R π L) eqn:H; [|done].
    apply a_point_Some in H as (τR & f & _ & _ & Ha' & _). congruence.
  Qed.

  Lemma a_point_no_entry A R π L : A !! R = None → a_point DD Θ A R π L = None.
  Proof.
    intros Ha. destruct (a_point DD Θ A R π L) eqn:H; [|done].
    apply a_point_Some in H as (τR & f & _ & _ & Ha' & _). congruence.
  Qed.

  Lemma a_point_proper A1 A2 R π L :
    AEnvEq A1 A2 → opt_rel AEnvEq (a_point DD Θ A1 R π L) (a_point DD Θ A2 R π L).
  Proof.
    intros H. unfold a_point. destruct (Θ !! R) as [τR|]; simpl; try done.
    destruct (decide (PathOf DD τR π)); [|done]. pose proof (H R) as HR.
    destruct (A1 !! R) as [[|f]|], (A2 !! R) as [[|g]|]; simpl in HR; try done.
    simpl. apply AEnvEq_insert; [done|]. simpl. by apply fam_point_proper.
  Qed.

  Lemma a_point_observe_at A R π L A' :
    a_point DD Θ A R π L = Some A' → Observe DD Θ A' R π (OLoc (MkLoc L (MkPos R π))).
  Proof.
    intros (τR & f & HΘ & Hp & Ha & ->)%a_point_Some. apply Observe_loc_iff.
    exists τR, (fam_point f π L), L. split_and!; try done.
    - by rewrite lookup_insert.
    - apply fam_point_at.
  Qed.

  (** Every other path of the region, and every other region, is observed
      as before. *)
  Lemma a_point_observe_ne A R π L A' π' o :
    a_point DD Θ A R π L = Some A' → π' ≠ π → Observe DD Θ A' R π' o ↔ Observe DD Θ A R π' o.
  Proof.
    intros (τR & f & HΘ & Hp & Ha & ->)%a_point_Some Hne. destruct o as [|l].
    - rewrite !Observe_phi_iff, lookup_insert, Ha. naive_solver.
    - rewrite !Observe_loc_iff. split.
      + intros (τ' & g & L' & H1 & H2 & H3 & H4 & H5). rewrite lookup_insert in H3.
        injection H3 as <-. rewrite fam_point_ne in H4 by done. eauto 10.
      + intros (τ' & g & L' & H1 & H2 & H3 & H4 & H5). rewrite Ha in H3. injection H3 as <-.
        exists τ', (fam_point f π L), L'. rewrite lookup_insert, fam_point_ne by done. eauto 10.
  Qed.

  Lemma a_point_other A R π L A' R' π' o :
    a_point DD Θ A R π L = Some A' → R' ≠ R → Observe DD Θ A' R' π' o ↔ Observe DD Θ A R' π' o.
  Proof.
    intros (τR & f & _ & _ & _ & ->)%a_point_Some Hne. apply Observe_same_entry.
    by rewrite lookup_insert_ne.
  Qed.

  (** ** 5. Descendant-set update

      Defined for arbitrary declarations, and on an infinite descendant set:
      the first [a_desc_spec] (CORRESPONDENCE-HISTORY.md#milestone-3)
      assumed [⊢data] to build a finite override. *)

  Lemma a_desc_Some A R π L A' :
    a_desc DD Θ A R π L = Some A' ↔
    ∃ τR f, Θ !! R = Some τR ∧ PathOf DD τR π ∧ A !! R = Some (Started f) ∧
      A' = <[R := Started (fam_desc DD τR π L f)]> A.
  Proof.
    unfold a_desc. split.
    - destruct (Θ !! R) as [τR|] eqn:HΘ; [|done]. simpl.
      destruct (decide (PathOf DD τR π)) as [Hp|]; [|done].
      destruct (A !! R) as [[|f]|] eqn:Ha; [done| |done]. intros [= <-]. eauto 10.
    - intros (τR & f & HΘ & Hp & Ha & ->). rewrite HΘ. simpl. rewrite decide_True by done. by rewrite Ha.
  Qed.

  Lemma a_desc_unstarted A R π L : A !! R = Some Unstarted → a_desc DD Θ A R π L = None.
  Proof.
    intros Ha. destruct (a_desc DD Θ A R π L) eqn:H; [|done].
    apply a_desc_Some in H as (τR & f & _ & _ & Ha' & _). congruence.
  Qed.

  Lemma a_desc_no_entry A R π L : A !! R = None → a_desc DD Θ A R π L = None.
  Proof.
    intros Ha. destruct (a_desc DD Θ A R π L) eqn:H; [|done].
    apply a_desc_Some in H as (τR & f & _ & _ & Ha' & _). congruence.
  Qed.

  Lemma a_desc_proper A1 A2 R π L :
    AEnvEq A1 A2 → opt_rel AEnvEq (a_desc DD Θ A1 R π L) (a_desc DD Θ A2 R π L).
  Proof.
    intros H. unfold a_desc. destruct (Θ !! R) as [τR|]; simpl; try done.
    destruct (decide (PathOf DD τR π)); [|done]. pose proof (H R) as HR.
    destruct (A1 !! R) as [[|f]|], (A2 !! R) as [[|g]|]; simpl in HR; try done.
    simpl. apply AEnvEq_insert; [done|]. simpl. by apply fam_desc_proper.
  Qed.

  Lemma a_desc_observe_in A R π L A' π' :
    a_desc DD Θ A R π L = Some A' → Desc DD (default (MkTy 0) (Θ !! R)) π π' →
    Observe DD Θ A' R π' (OLoc (MkLoc L (MkPos R π'))).
  Proof.
    intros (τR & f & HΘ & Hp & Ha & ->)%a_desc_Some. rewrite HΘ. simpl. intros Hd.
    apply Observe_loc_iff. exists τR, (fam_desc DD τR π L f), L. split_and!; try done.
    - by eapply Desc_PathOf.
    - by rewrite lookup_insert.
    - by apply fam_desc_in.
  Qed.

  (** Outside [Desc(R, π)] every path is observed as before. *)
  Lemma a_desc_observe_out A R π L A' π' o :
    a_desc DD Θ A R π L = Some A' → ¬ Desc DD (default (MkTy 0) (Θ !! R)) π π' →
    Observe DD Θ A' R π' o ↔ Observe DD Θ A R π' o.
  Proof.
    intros (τR & f & HΘ & Hp & Ha & ->)%a_desc_Some. rewrite HΘ. simpl. intros Hn.
    destruct o as [|l].
    - rewrite !Observe_phi_iff, lookup_insert, Ha. naive_solver.
    - rewrite !Observe_loc_iff. split.
      + intros (τ' & g & L' & H1 & H2 & H3 & H4 & H5). rewrite lookup_insert in H3.
        injection H3 as <-. rewrite fam_desc_out in H4 by done. eauto 10.
      + intros (τ' & g & L' & H1 & H2 & H3 & H4 & H5). rewrite Ha in H3. injection H3 as <-.
        exists τ', (fam_desc DD τR π L f), L'. rewrite lookup_insert, fam_desc_out by done. eauto 10.
  Qed.

  Lemma a_desc_other A R π L A' R' π' o :
    a_desc DD Θ A R π L = Some A' → R' ≠ R → Observe DD Θ A' R' π' o ↔ Observe DD Θ A R' π' o.
  Proof.
    intros (τR & f & _ & _ & _ & ->)%a_desc_Some Hne. apply Observe_same_entry.
    by rewrite lookup_insert_ne.
  Qed.

  (** ** Formation preservation *)

  Lemma AShape_insert A R A' : AShape DD Θ A → a_insert A R = Some A' → AShape DD Θ A'.
  Proof.
    intros Hs [_ ->]%a_insert_Some R' f Ha. destruct (decide (R' = R)) as [->|Hne].
    - by rewrite lookup_insert in Ha.
    - rewrite lookup_insert_ne in Ha by done. by apply Hs.
  Qed.

  Lemma AOfSort_insert A R A' : AOfSort DD Θ A → a_insert A R = Some A' → AOfSort DD Θ A'.
  Proof.
    intros Hs [_ ->]%a_insert_Some R' f Ha. destruct (decide (R' = R)) as [->|Hne].
    - by rewrite lookup_insert in Ha.
    - rewrite lookup_insert_ne in Ha by done. by apply Hs.
  Qed.

  Lemma AShape_remove A R : AShape DD Θ A → AShape DD Θ (a_remove A R).
  Proof.
    intros Hs R' f Ha. unfold a_remove in Ha. destruct (decide (R' = R)) as [->|Hne].
    - by rewrite lookup_delete in Ha.
    - rewrite lookup_delete_ne in Ha by done. by apply Hs.
  Qed.

  Lemma AOfSort_remove A R : AOfSort DD Θ A → AOfSort DD Θ (a_remove A R).
  Proof.
    intros Hs R' f Ha. unfold a_remove in Ha. destruct (decide (R' = R)) as [->|Hne].
    - by rewrite lookup_delete in Ha.
    - rewrite lookup_delete_ne in Ha by done. by apply Hs.
  Qed.

  Lemma AOfSort_start A R L A' : AOfSort DD Θ A → a_start DD Θ A R L = Some A' → AOfSort DD Θ A'.
  Proof.
    intros Hs (τR & HΘ & ->)%a_start_Some R' f Ha. destruct (decide (R' = R)) as [->|Hne].
    - rewrite lookup_insert in Ha. injection Ha as <-. exists τR. split; [done|].
      intros π. apply fam_const_is_Some.
    - rewrite lookup_insert_ne in Ha by done. by apply Hs.
  Qed.

  Lemma AShape_start A R L A' : AShape DD Θ A → a_start DD Θ A R L = Some A' → AShape DD Θ A'.
  Proof.
    intros Hs (τR & HΘ & ->)%a_start_Some R' f Ha. destruct (decide (R' = R)) as [->|Hne].
    - rewrite lookup_insert in Ha. injection Ha as <-. exists τR. split; [done|].
      intros π L' HL. by apply fam_const_Some in HL as [_ ?].
    - rewrite lookup_insert_ne in Ha by done. by apply Hs.
  Qed.

  (** A point update keeps a family total, and keeps it on the paths of its
      region's type. *)
  Lemma AOfSort_point A R π L A' : AOfSort DD Θ A → a_point DD Θ A R π L = Some A' → AOfSort DD Θ A'.
  Proof.
    intros Hs (τR & f & HΘ & Hp & Ha & ->)%a_point_Some R' f' Ha'.
    destruct (decide (R' = R)) as [->|Hne].
    - rewrite lookup_insert in Ha'. injection Ha' as <-.
      destruct (Hs R f Ha) as (τR' & HΘ' & Htot). rewrite HΘ in HΘ'. injection HΘ' as <-.
      exists τR. split; [done|]. intros π'. destruct (decide (π' = π)) as [->|Hne'].
      + rewrite fam_point_at. split; [done|by eexists].
      + rewrite fam_point_ne by done. apply Htot.
    - rewrite lookup_insert_ne in Ha' by done. by apply Hs.
  Qed.

  Lemma AShape_point A R π L A' : AShape DD Θ A → a_point DD Θ A R π L = Some A' → AShape DD Θ A'.
  Proof.
    intros Hs (τR & f & HΘ & Hp & Ha & ->)%a_point_Some R' f' Ha'.
    destruct (decide (R' = R)) as [->|Hne].
    - rewrite lookup_insert in Ha'. injection Ha' as <-.
      destruct (Hs R f Ha) as (τR' & HΘ' & Hk). rewrite HΘ in HΘ'. injection HΘ' as <-.
      exists τR. split; [done|]. intros π' L' HL. destruct (decide (π' = π)) as [->|Hne'].
      + done.
      + rewrite fam_point_ne in HL by done. by eapply Hk.
    - rewrite lookup_insert_ne in Ha' by done. by apply Hs.
  Qed.

  (** A descendant-set update keeps a family on the paths of its region's
      type, and total where it was. Its first version
      (CORRESPONDENCE-HISTORY.md#milestone-3) assumed name uniqueness to
      decide the descendant set; the exact decision removes it. *)
  Lemma AShape_desc A R π L A' : AShape DD Θ A → a_desc DD Θ A R π L = Some A' → AShape DD Θ A'.
  Proof.
    intros Hs (τR & f & HΘ & Hp & Ha & ->)%a_desc_Some R' f0 Ha'.
    destruct (decide (R' = R)) as [->|Hne].
    - rewrite lookup_insert in Ha'. injection Ha' as <-.
      destruct (Hs R f Ha) as (τR' & HΘ' & Hk). rewrite HΘ in HΘ'. injection HΘ' as <-.
      exists τR. split; [done|]. intros π' L' HL.
      destruct (decide (Desc DD τR π π')) as [Hd|Hd]; [by eapply Desc_PathOf|].
      rewrite fam_desc_out in HL by done. by eapply Hk.
    - rewrite lookup_insert_ne in Ha' by done. by apply Hs.
  Qed.

  Lemma AOfSort_desc A R π L A' : AOfSort DD Θ A → a_desc DD Θ A R π L = Some A' → AOfSort DD Θ A'.
  Proof.
    intros Hs (τR & f & HΘ & Hp & Ha & ->)%a_desc_Some R' f0 Ha'.
    destruct (decide (R' = R)) as [->|Hne].
    - rewrite lookup_insert in Ha'. injection Ha' as <-.
      destruct (Hs R f Ha) as (τR' & HΘ' & Htot). rewrite HΘ in HΘ'. injection HΘ' as <-.
      exists τR. split; [done|]. intros π'.
      destruct (decide (Desc DD τR π π')) as [Hd|Hd].
      + rewrite fam_desc_in by done. split; [intros _; by eapply Desc_PathOf|by eexists].
      + rewrite fam_desc_out by done. apply Htot.
    - rewrite lookup_insert_ne in Ha' by done. by apply Hs.
  Qed.
End ops.
