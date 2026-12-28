(** * [Cσ] and [Aσ] at several roots: examples (def:locsubst)

    Constraint environments:
    - [exle_cenv_shared]: two roots at one domain region; [σ] is injective
      on [dom C], each binding holds at its rewritten key, and a [start]
      value keeps its bare region, a domain region;
    - [exle_cenv_moved_moved]: two moved keys with one image. [Cσ] is
      undefined, and the key image would lose both bindings;
    - [exle_cenv_moved_unmoved]: a moved key landing on a key [σ] fixes, at
      one root. [Cσ] is undefined, while the one-root [sl_cenv] (outside
      lem:subst-loc's hypotheses) drops both.

    Allocation environments:
    - [exle_aenv_shared]: one domain region with two roots, a partial
      family, and a target region with an unrelated family of its own:
      beneath the prefix only the moved family counts, and where it is
      undefined nothing is held; outside the prefix the target's family
      is kept;
    - [exle_aenv_disjoint]: two domain regions with apart target prefixes
      in one region that held nothing;
    - [exle_aenv_overlap]: nested prefixes, not prefix-separated, no [Aσ];
    - [exle_aenv_sources]: an absent and an unstarted source region
      contribute nothing, even where the target's own family is defined;
    - [exle_aenv_chain]: [R1 → R2], [R2 → R3]. [R2] is a target and a
      domain region and has no key; [R3] holds [R2]'s original family,
      rewritten, not [R1]'s moved one;
    - [exle_aenv_self]: a self-target [R1 → R1.(K,1)]. [Aσ] has no [R1];
      the one-root [sl_aenv] keeps [R1]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Syntax Envs Subst LocAction LocSubstEnv Results.LocSubstEnv.

Local Ltac dec := apply (bool_decide_unpack _); reflexivity.

Module ExLSEnv.
  Definition La := MkAtom 0.
  Definition Lb := MkAtom 1.
  Definition Lc := MkAtom 2.
  Definition Ld := MkAtom 3.
  Definition R1 := MkRegion 1.
  Definition R2 := MkRegion 2.
  Definition R3 := MkRegion 3.
  Definition K := MkCon 0.
  Definition k0 := MkKey K 1.
  Definition k1 := MkKey K 2.
  Definition τ := MkTy 0.
  Definition lc (L : Atom) (R : Region) (π : Path) : Loc := MkLoc L (MkPos R π).

  (** Two roots at [R1], one prefix [R3.(K,1)]. *)
  Definition σs : LocSubst := MkLS [(La, R1); (Lb, R1)] [lc Lc R3 [k0]; lc Ld R3 [k0]].
  (** Two roots, two domain regions, one target location. *)
  Definition σn : LocSubst := MkLS [(La, R1); (Lb, R2)] [lc Lc R3 []; lc Lc R3 []].
  (** Two domain regions, apart prefixes in [R3]. *)
  Definition σd : LocSubst := MkLS [(La, R1); (Lb, R2)] [lc Lc R3 [k0]; lc Ld R3 [k1]].
  (** Two domain regions, nested prefixes in [R3]. *)
  Definition σp : LocSubst := MkLS [(La, R1); (Lb, R2)] [lc Lc R3 []; lc Ld R3 [k0]].
  (** A chain: [R1] to [R2], [R2] to [R3]. *)
  Definition σc : LocSubst := MkLS [(La, R1); (Lb, R2)] [lc Lc R2 []; lc Ld R3 []].
  (** One root, moved onto [R3] at the empty path. *)
  Definition σ1 : LocSubst := sl_sigma La R1 Lc R3 [].
  (** A self-target. *)
  Definition σself : LocSubst := sl_sigma La R1 Lc R1 [k0].

  (** [R1]'s family: defined at [ε] and [(K,2)] only. *)
  Definition f1 : Family := λ q, if decide (q = []) then Some La else if decide (q = [k1]) then Some Lb else None.
  (** [R2]'s family: defined at [ε] only. *)
  Definition f2 : Family := λ q, if decide (q = []) then Some Lb else None.
  (** [R3]'s own family: defined everywhere. *)
  Definition g3 : Family := λ _, Some Ld.
End ExLSEnv.
Import ExLSEnv.

(** Finite maps are read by their lookup laws, never by evaluation. *)
Local Ltac neq := unfold lc, La, Lb, Lc, Ld, R1, R2, R3, k0, k1; congruence.
Local Ltac lk := repeat first [rewrite lookup_insert | rewrite lookup_insert_ne by neq | rewrite lookup_singleton
  | rewrite lookup_singleton_ne by neq].
Local Ltac indom := rewrite !dom_insert_L, ?dom_singleton_L; set_solver.
Local Ltac tgt h := unfold ls_tgt; cbv beta;
  match goal with |- context [ls_hit ?s ?r ?q] => replace (ls_hit s r q) with h by reflexivity end;
  cbv beta iota; lk; reflexivity.

(** ** Constraint environments *)

Definition exle_Cs : CEnv := {[ lc La R1 [] := LStart R1 τ; lc Lb R1 [k1] := LAdvTags (lc La R1 []) K ]}.

Lemma exle_cs_inj : LSCInj σs exle_Cs.
Proof.
  intros k1' k2' H1 H2 Heq. unfold exle_Cs in H1, H2. rewrite !dom_insert_L, dom_singleton_L in H1, H2.
  set_unfold in H1. set_unfold in H2.
  destruct H1 as [->| ->], H2 as [->| ->]; try done; exfalso; revert Heq; cbv; congruence.
Qed.

Theorem exle_cenv_shared :
  LSCInj σs exle_Cs ∧ ls_cenv_def σs exle_Cs = Some (ls_cenv σs exle_Cs) ∧
  ls_cenv σs exle_Cs !! lc Lc R3 [k0] = Some (LStart R1 τ) ∧
  ls_cenv σs exle_Cs !! lc Ld R3 [k0; k1] = Some (LAdvTags (lc Lc R3 [k0]) K).
Proof.
  pose proof exle_cs_inj as H. split_and!; [done|by apply ls_cenv_def_Some| |].
  - change (lc Lc R3 [k0]) with (ls_loc σs (lc La R1 [])).
    rewrite (ls_cenv_binding σs exle_Cs H (lc La R1 []) (LStart R1 τ)); [reflexivity|unfold exle_Cs; lk; reflexivity].
  - change (lc Ld R3 [k0; k1]) with (ls_loc σs (lc Lb R1 [k1])).
    rewrite (ls_cenv_binding σs exle_Cs H (lc Lb R1 [k1]) (LAdvTags (lc La R1 []) K)); [reflexivity|unfold exle_Cs; lk; reflexivity].
Qed.

Definition exle_Cn : CEnv := {[ lc La R1 [] := LStart R1 τ; lc Lb R2 [] := LAfter (MkLTy τ (lc Lb R2 [])) ]}.

Theorem exle_cenv_moved_moved :
  ls_loc σn (lc La R1 []) = ls_loc σn (lc Lb R2 []) ∧ ¬ LSCInj σn exle_Cn ∧ ls_cenv_def σn exle_Cn = None ∧
  ls_cenv σn exle_Cn !! lc Lc R3 [] = None.
Proof.
  assert (Heq : ls_loc σn (lc La R1 []) = ls_loc σn (lc Lb R2 [])) by reflexivity.
  assert (Hn : ¬ LSCInj σn exle_Cn).
  { intros H. assert (E : lc La R1 [] = lc Lb R2 []) by (apply H; [unfold exle_Cn; indom|unfold exle_Cn; indom|done]).
    revert E. neq. }
  split_and!; [done|done|by apply ls_cenv_def_None|].
  change (lc Lc R3 []) with (ls_loc σn (lc La R1 [])).
  apply (ls_cenv_collision σn exle_Cn _ (lc Lb R2 [])); [unfold exle_Cn; indom|unfold exle_Cn; indom|neq|done].
Qed.

Definition exle_C1 : CEnv := {[ lc La R1 [] := LStart R1 τ; lc Lc R3 [] := LStart R3 τ ]}.

Theorem exle_cenv_moved_unmoved :
  ls_loc σ1 (lc La R1 []) = lc Lc R3 [] ∧ ls_loc σ1 (lc Lc R3 []) = lc Lc R3 [] ∧
  ¬ LSCInj σ1 exle_C1 ∧ ls_cenv_def σ1 exle_C1 = None ∧
  sl_cenv La R1 Lc R3 [] exle_C1 !! lc Lc R3 [] = None.
Proof.
  assert (Hn : ¬ LSCInj σ1 exle_C1).
  { intros H. assert (E : lc La R1 [] = lc Lc R3 []) by (apply H; [unfold exle_C1; indom|unfold exle_C1; indom|reflexivity]).
    revert E. neq. }
  split_and!; [reflexivity|reflexivity|done|by apply ls_cenv_def_None|].
  rewrite <-ls_cenv_sl. change (lc Lc R3 []) with (ls_loc σ1 (lc La R1 [])).
  apply (ls_cenv_collision σ1 exle_C1 _ (lc Lc R3 [])); [unfold exle_C1; indom|unfold exle_C1; indom|neq|reflexivity].
Qed.

(** ** Allocation environments *)

Definition exle_As : AEnv := {[ R1 := Started f1; R3 := Started g3 ]}.

Theorem exle_aenv_shared :
  PrefixSep σs ∧ ls_aenv σs exle_As !! R1 = None ∧ ls_aenv σs exle_As !! R3 = Some (Started (ls_tgt σs exle_As R3)) ∧
  ls_tgt σs exle_As R3 [k0] = Some Lc ∧ ls_tgt σs exle_As R3 [k0; k1] = Some Ld ∧
  ls_tgt σs exle_As R3 [k0; k0] = None ∧ g3 [k0; k0] = Some Ld ∧
  ls_tgt σs exle_As R3 [k1] = Some Ld.
Proof.
  split_and!; [dec|apply ls_aenv_domain; dec|apply ls_aenv_target; dec| | | |reflexivity|]; unfold exle_As.
  - tgt (Some (R1, @nil Key)).
  - tgt (Some (R1, [k1])).
  - tgt (Some (R1, [k0])).
  - tgt (@None (Region * Path)).
Qed.

Definition exle_Ad : AEnv := {[ R1 := Started f1; R2 := Started f2 ]}.

Theorem exle_aenv_disjoint :
  PrefixSep σd ∧ exle_Ad !! R3 = None ∧ ls_aenv σd exle_Ad !! R3 = Some (Started (ls_tgt σd exle_Ad R3)) ∧
  ls_aenv σd exle_Ad !! R1 = None ∧ ls_aenv σd exle_Ad !! R2 = None ∧
  ls_tgt σd exle_Ad R3 [k0] = Some Lc ∧ ls_tgt σd exle_Ad R3 [k0; k1] = Some Lb ∧ ls_tgt σd exle_Ad R3 [k1] = Some Ld ∧
  ls_tgt σd exle_Ad R3 [] = None.
Proof.
  split_and!; [dec|unfold exle_Ad; lk; reflexivity|apply ls_aenv_target; dec|apply ls_aenv_domain; dec
    |apply ls_aenv_domain; dec| | | |]; unfold exle_Ad.
  - tgt (Some (R1, @nil Key)).
  - tgt (Some (R1, [k1])).
  - tgt (Some (R2, @nil Key)).
  - tgt (@None (Region * Path)).
Qed.

Theorem exle_aenv_overlap : ¬ PrefixSep σp ∧ ls_aenv_def σp exle_Ad = None.
Proof. assert (H : ¬ PrefixSep σp) by dec. split; [done|by apply ls_aenv_def_None]. Qed.

Definition exle_Aso : AEnv := {[ R2 := Unstarted; R3 := Started g3 ]}.

Theorem exle_aenv_sources :
  PrefixSep σd ∧ exle_Aso !! R1 = None ∧ g3 [k0] = Some Ld ∧ ls_tgt σd exle_Aso R3 [k0] = None ∧ ls_tgt σd exle_Aso R3 [k1] = None ∧
  ls_tgt σd exle_Aso R3 [k0; k1] = None ∧ ls_tgt σd exle_Aso R3 [] = Some Ld.
Proof.
  split_and!; [dec|unfold exle_Aso; lk; reflexivity|reflexivity| | | |]; unfold exle_Aso.
  - tgt (Some (R1, @nil Key)).
  - tgt (Some (R2, @nil Key)).
  - tgt (Some (R1, [k1])).
  - tgt (@None (Region * Path)).
Qed.

Definition exle_Ac : AEnv := {[ R1 := Started f1; R2 := Started f2; R3 := Unstarted ]}.

Theorem exle_aenv_chain :
  PrefixSep σc ∧ R2 ∈ ls_tregions σc ∧ R2 ∈ ls_dregions σc ∧
  ls_aenv σc exle_Ac !! R1 = None ∧ ls_aenv σc exle_Ac !! R2 = None ∧
  ls_aenv σc exle_Ac !! R3 = Some (Started (ls_tgt σc exle_Ac R3)) ∧
  ls_tgt σc exle_Ac R3 [] = Some Ld ∧ ls_loc σc (lc La R1 []) = lc Lc R2 [] ∧
  ls_aenv_def σc exle_Ac = Some (ls_aenv σc exle_Ac).
Proof.
  split_and!; [dec|dec|dec|apply ls_aenv_domain; dec|apply ls_aenv_domain; dec|apply ls_aenv_target; dec
    | |reflexivity|apply ls_aenv_def_Some; dec].
  unfold exle_Ac. tgt (Some (R2, @nil Key)).
Qed.

Theorem exle_aenv_self :
  R1 ∈ ls_tregions σself ∧ ls_aenv σself exle_As !! R1 = None ∧
  sl_aenv La R1 Lc R1 [k0] exle_As !! R1 = Some (Started (sl_tgt La R1 Lc R1 [k0] exle_As)) ∧
  sl_tgt La R1 Lc R1 [k0] exle_As [k0] = Some Lc.
Proof.
  destruct (sl_self_mismatch La R1 Lc [k0] exle_As) as [H1 H2]. split_and!; [dec|exact H1|exact H2|].
  unfold sl_tgt, exle_As. cbv beta. replace (strip_prefix [k0] [k0]) with (Some (@nil Key)) by reflexivity. cbv beta iota. lk.
  reflexivity.
Qed.
