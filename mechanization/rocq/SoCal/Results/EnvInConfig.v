(** * Freshness and environment-name containment (lem:env-in-config)

    Under environment-name containment ([Grounded], def:grounded) for
    [S;M;e] and declarations [fd⃗], a location atom or region fresh for the
    transition's objects ([transition_names]: [S], [M], [e], [fd⃗], the
    dynamic freshness convention, def:fresh-dynamic) occurs in none of
    [Γ, Σ, C, A, N, U] ([lem_env_in_config], [env_fresh_six]). At [A] the
    occurrence relation is [AEnvOcc]: a key, or an atom some family returns
    at some path. Families are functions; nothing assumes their support is
    finite, and nothing assumes a fresh name exists.

    The avoidance half (def:avoids). An object checked for avoidance is
    given by the list of names occurring in it ([ObjAvoids]). It is
    {e built from fresh names} when {e every} atom and region occurring in
    it is fresh ([AllFresh]). Then it avoids [e]: no atom or region of it
    is bound by a [letloc], a [letregion] or a [case] clause's annotation of
    [e] ([lem_env_in_config_avoids]). One fresh name in an object says
    nothing about the others: [ObjAvoids_app] splits avoidance per part,
    and [not_ObjAvoids] shows an object with one bound name fails it
    whatever else it carries. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Store Syntax Names Results.Names Envs Rename Typing Coherent Prepare Results.OutputAtoms.

(** [a] occurs in none of the transition's objects. *)
Definition FreshTr (S : Store) (M : MEnv) (e : Expr) (FD : list FunDecl) (a : Name) : Prop :=
  Fresh a (transition_names S M e FD).

Lemma FreshTr_parts S M e FD a :
  FreshTr S M e FD a ↔ a ∉ store_names S ∧ a ∉ menv_names M ∧ a ∉ expr_names e ∧ a ∉ fundecls_names FD.
Proof. unfold FreshTr, Fresh, transition_names. rewrite !elem_of_app. tauto. Qed.

(** The six environments, one by one. *)
Definition FreshSix (G : TyCtx) (Ω : AlCtx) (a : Name) : Prop :=
  a ∉ tenv_names (tc_G G) ∧ a ∉ locset_names (tc_S G) ∧ a ∉ cenv_names (tc_C G) ∧
  (∀ R s, ac_A Ω !! R = Some s → a ≠ NRegion R ∧ ¬ AStateOcc s a) ∧
  a ∉ locset_names (ac_N Ω) ∧ a ∉ locset_names (ac_U Ω).

Lemma FreshSix_iff G Ω a : FreshSix G Ω a ↔ ¬ StaticOcc G Ω a.
Proof.
  unfold FreshSix, StaticOcc, AEnvOcc. split.
  - intros (H1 & H2 & H3 & H4 & H5 & H6) [H|[H|[H|[(R & s & Hs & Ho)|[H|H]]]]]; try done.
    destruct (H4 R s Hs) as [Hne Hns]. by destruct Ho.
  - intros H. split_and!; try (intros Ha; apply H; tauto).
    intros R s Hs. split; intros Ha; apply H; do 3 right; left; exists R, s; tauto.
Qed.

(** lem:env-in-config, first half. *)
Theorem lem_env_in_config G Ω S M e FD a :
  Grounded G Ω M e FD → sort_of a ≠ 2 → FreshTr S M e FD a → ¬ StaticOcc G Ω a.
Proof.
  intros Hg Hs Hf Hocc. apply FreshTr_parts in Hf as (_ & HM & He & HF).
  apply (Hg a Hs) in Hocc. rewrite !elem_of_app in Hocc. tauto.
Qed.

Corollary env_fresh_six G Ω S M e FD a :
  Grounded G Ω M e FD → sort_of a ≠ 2 → FreshTr S M e FD a → FreshSix G Ω a.
Proof. intros. apply FreshSix_iff. by eapply lem_env_in_config. Qed.

(** ** Avoidance (def:avoids) *)

(** An object, by the names occurring in it, avoids [e]: none of its atoms
    and regions is bound in [e]. *)
Definition ObjAvoids (ns : list Name) (e : Expr) : Prop :=
  ∀ n, n ∈ ns → sort_of n ≠ 2 → n ∉ expr_binders e.

(** Built from fresh names: every atom and region occurring in it fresh. *)
Definition AllFresh (S : Store) (M : MEnv) (e : Expr) (FD : list FunDecl) (ns : list Name) : Prop :=
  ∀ n, n ∈ ns → sort_of n ≠ 2 → FreshTr S M e FD n.

(** lem:env-in-config, second half. *)
Theorem lem_env_in_config_avoids S M e FD ns : AllFresh S M e FD ns → ObjAvoids ns e.
Proof.
  intros Hf n Hn Hs Hb. destruct (proj1 (FreshTr_parts _ _ _ _ _) (Hf n Hn Hs)) as (_ & _ & He & _).
  by apply He, expr_binders_names.
Qed.

(** Avoidance is per name: an entry avoids [e] exactly when each of its
    parts does. *)
Lemma ObjAvoids_app ns1 ns2 e : ObjAvoids (ns1 ++ ns2) e ↔ ObjAvoids ns1 e ∧ ObjAvoids ns2 e.
Proof.
  unfold ObjAvoids. split.
  - intros H. split; intros n Hn; apply H; set_solver.
  - intros [H1 H2] n Hn. apply elem_of_app in Hn as [Hn|Hn]; [by apply H1|by apply H2].
Qed.

(** One bound atom or region defeats avoidance, whatever fresh names the
    object also carries. *)
Lemma not_ObjAvoids ns e n : n ∈ ns → sort_of n ≠ 2 → n ∈ expr_binders e → ¬ ObjAvoids ns e.
Proof. intros Hn Hs Hb H. by apply (H n Hn Hs). Qed.

(** The objects def:avoids names: a map entry [k ↦ v] (both checked), a
    member of a set, a substitution's source or target. *)
Definition cenv_entry_names (l : Loc) (le : LocExpr) : list Name := loc_names l ++ locexpr_names le.

Corollary env_in_config_entry S M e FD l le :
  AllFresh S M e FD (cenv_entry_names l le) → ObjAvoids (cenv_entry_names l le) e.
Proof. apply lem_env_in_config_avoids. Qed.

Corollary env_in_config_member S M e FD l :
  AllFresh S M e FD (loc_names l) → ObjAvoids (loc_names l) e.
Proof. apply lem_env_in_config_avoids. Qed.
