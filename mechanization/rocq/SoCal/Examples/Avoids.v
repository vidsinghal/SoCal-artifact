(** * Bound-name avoidance: examples (def:avoids)

    Each example separates two things the definition keeps apart:
    - a substitution's source from its target ([exav_source_not_target],
      [exav_target_not_source]);
    - a map entry's key from its value ([exav_key_not_value],
      [exav_value_not_key]), a [start] value's bare region counting
      ([exav_start_region]), an allocation entry's family atoms counting
      ([exav_aenv_family]);
    - a region from a path ([exav_region_not_path]): a [letregion]-bound
      region makes every location there fail, at every path, and a location
      at another region avoids at every path;
    - the three binder classes from variable binders: a [let]-bound or
      clause-bound variable is not checked ([exav_var_binder_ignored],
      [exav_clause_var_ignored]); a clause annotation binds its atom, not
      its region ([exav_clause_atom]);
    - avoidance from freshness: an atom occurring free in [e] avoids [e]
      ([exav_not_freshness]);
    - a region substitution's source from its target
      ([exav_region_subst]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Syntax Envs Names Subst Avoids Results.Avoids.

Local Ltac dec := apply (bool_decide_unpack _); reflexivity.

Module ExAvoids.
  Definition La := MkAtom 0.
  Definition Lb := MkAtom 1.
  Definition Lc := MkAtom 2.
  Definition Ra := MkRegion 0.
  Definition Rb := MkRegion 1.
  Definition x := MkVar 0.
  Definition y := MkVar 1.
  Definition τ := MkTy 0.
  Definition K := MkCon 0.
  Definition k0 := MkKey K 1.
  Definition lc (L : Atom) (R : Region) (π : Path) : Loc := MkLoc L (MkPos R π).

  (** [letloc Lb^{Ra} = start Ra : τ in x]: binds the atom [Lb]. *)
  Definition e_ll : Expr := ELetLoc (lc Lb Ra []) (LStart Ra τ) (EVal (VVar x)).
  (** [letregion Rb : τ in x]: binds the region [Rb]. *)
  Definition e_lr : Expr := ELetRegion Rb τ (EVal (VVar x)).
  (** [let x : τ@La^{Ra} = y in x]: binds only the variable [x]. *)
  Definition e_let : Expr := ELet x (MkLTy τ (lc La Ra [])) (EVal (VVar y)) (EVal (VVar x)).
  (** [case y of K (x : τ@Lc^{Ra}) → x]: binds the variable [x] and the
      annotation's atom [Lc], not its region [Ra]. *)
  Definition e_case : Expr := ECase (VVar y) [PClause K [(x, MkLTy τ (lc Lc Ra []))] (EVal (VVar x))].
  (** [La^{Ra}]: names [La], binds nothing. *)
  Definition e_free : Expr := EVal (VLoc (lc La Ra [])).

  (** A substitution [La^{Ra} ↦ Lb^{Rb.(K,1)}] and one [Lb^{Ra} ↦ La^{Rb}]. *)
  Definition σ1 : LocSubst := MkLS [(La, Ra)] [lc Lb Rb [k0]].
  Definition σ2 : LocSubst := MkLS [(Lb, Ra)] [lc La Rb []].
End ExAvoids.
Import ExAvoids.

Theorem exav_source_not_target : ls_source_avoids σ1 e_ll ∧ ¬ ls_target_avoids σ1 e_ll.
Proof.
  split.
  - intros q ->%elem_of_list_singleton. rewrite ls_source_avoids_at_iff. split; dec.
  - intros H. assert (Ht : lc Lb Rb [k0] ∈ ls_targets σ1) by by apply elem_of_list_singleton.
    apply H in Ht. unfold ls_target_avoids_at in Ht. rewrite loc_avoids_iff in Ht. destruct Ht as [H1 _]. apply H1. dec.
Qed.

Theorem exav_target_not_source : ¬ ls_source_avoids σ2 e_ll ∧ ls_target_avoids σ2 e_ll.
Proof.
  split.
  - intros H. assert (Hq : (Lb, Ra) ∈ ls_roots σ2) by by apply elem_of_list_singleton.
    apply H in Hq. rewrite ls_source_avoids_at_iff in Hq. destruct Hq as [H1 _]. apply H1. dec.
  - intros t ->%elem_of_list_singleton. unfold ls_target_avoids_at. rewrite loc_avoids_iff. split; dec.
Qed.

(** [La^{Ra} ↦ advanceTags(Lb^{Ra}, K)]: the key avoids, the value does not. *)
Theorem exav_key_not_value :
  loc_avoids (lc La Ra []) e_ll ∧ ¬ cenv_entry_avoids (lc La Ra []) (LAdvTags (lc Lb Ra []) K) e_ll.
Proof.
  split; [rewrite loc_avoids_iff; split; dec|].
  rewrite cenv_entry_avoids_iff. intros [_ H]. apply (H (NAtom Lb)); dec.
Qed.

(** [Lb^{Ra} ↦ advanceTags(La^{Ra}, K)]: the value avoids, the key does not. *)
Theorem exav_value_not_key :
  (∀ n, n ∈ locexpr_names (LAdvTags (lc La Ra []) K) → n ∉ expr_binders e_ll) ∧
  ¬ cenv_entry_avoids (lc Lb Ra []) (LAdvTags (lc La Ra []) K) e_ll.
Proof.
  split.
  - intros n Hn. unfold locexpr_names in Hn. rewrite loc_names_spec in Hn.
    apply elem_of_cons in Hn as [->|Hn]; [dec|]. apply elem_of_list_singleton in Hn as ->. dec.
  - rewrite cenv_entry_avoids_iff. intros [H _]. rewrite loc_avoids_iff in H. destruct H as [H _]. apply H. dec.
Qed.

(** A [start] value's bare region is checked. *)
Theorem exav_start_region : loc_avoids (lc La Ra []) e_lr ∧ ¬ cenv_entry_avoids (lc La Ra []) (LStart Rb τ) e_lr.
Proof.
  split; [rewrite loc_avoids_iff; split; dec|].
  rewrite cenv_entry_avoids_iff. intros [_ H]. apply (H (NRegion Rb)); dec.
Qed.

(** An allocation entry: its region key avoids, an atom its family holds
    does not, so the entry does not. *)
Theorem exav_aenv_family :
  region_avoids Ra e_ll ∧ ¬ aenv_entry_avoids Ra (Started (λ _, Some Lb)) e_ll.
Proof.
  split; [rewrite region_avoids_iff; dec|].
  rewrite aenv_entry_avoids_iff. intros [_ H]. apply (H Lb); [by exists [], Lb|dec].
Qed.

(** The region decides, the path never does. *)
Theorem exav_region_not_path : (∀ π, ¬ loc_avoids (lc La Rb π) e_lr) ∧ (∀ π, loc_avoids (lc La Ra π) e_lr).
Proof.
  split; intros π; rewrite loc_avoids_iff; cbn [loc_atom loc_pos pos_region lc].
  - intros [_ H]. apply H. dec.
  - split; dec.
Qed.

(** A [let]-bound variable is no binder avoidance reads: the entry
    [x ↦ τ@La^{Ra}] avoids [e_let], which binds [x]. *)
Theorem exav_var_binder_ignored :
  NVar x ∈ expr_binders e_let ∧ tenv_entry_avoids x (MkLTy τ (lc La Ra [])) e_let.
Proof. split; [dec|]. rewrite tenv_entry_avoids_iff. rewrite loc_avoids_iff. split; dec. Qed.

Theorem exav_clause_var_ignored :
  NVar x ∈ expr_binders e_case ∧ tenv_entry_avoids x (MkLTy τ (lc La Rb [])) e_case.
Proof. split; [dec|]. rewrite tenv_entry_avoids_iff. rewrite loc_avoids_iff. split; dec. Qed.

(** A clause annotation binds its atom; its region is not bound. *)
Theorem exav_clause_atom : (∀ R π, ¬ loc_avoids (lc Lc R π) e_case) ∧ loc_avoids (lc La Ra []) e_case.
Proof.
  split.
  - intros R π. rewrite loc_avoids_iff. intros [H _]. apply H. dec.
  - rewrite loc_avoids_iff. split; dec.
Qed.

(** Avoidance is not freshness. *)
Theorem exav_not_freshness : NAtom La ∈ expr_names e_free ∧ loc_avoids (lc La Ra []) e_free.
Proof. split; [dec|]. rewrite loc_avoids_iff. split; dec. Qed.

(** A region substitution [Ra ↦ Rb]: the source avoids [letregion Rb],
    the target does not. *)
Theorem exav_region_subst : rs_source_avoids Ra e_lr ∧ ¬ rs_target_avoids Rb e_lr.
Proof. rewrite rs_source_avoids_iff, rs_target_avoids_iff. split; [dec|]. intros H. apply H. dec. Qed.
