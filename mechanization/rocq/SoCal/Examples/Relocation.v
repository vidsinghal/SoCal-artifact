(** * Relocations: examples (def:locsubst)

    Well-formed location substitutions and the relocations they induce
    ([ls_relocation]):
    - [σs]: two roots sharing one domain region [R1], one target prefix
      [R3.(K,1)]; a residual path is carried beneath the nonempty prefix
      ([exrl_shared_prefix]);
    - [σr]: [La] distinguished at [R1] and standing also at the domain
      region [R2], where it is kept and moved ([exrl_region_relative]); at
      a region that is no domain region it is fixed. The target-atom set
      must hold the roots' atoms: with the targets' atoms alone, [σr]'s
      action is no relocation ([exrl_TA_needs_roots]);
    - [σn]: two roots at two domain regions with one target location. The
      action is not injective ([exrl_not_injective]), and a set image
      holds one member for two ([exrl_set_collision]); a moved location
      lands on a location the action fixes ([exrl_lands_on_fixed]). Its
      action is a relocation and no bijection ([exrl_relocation_not_bijection]);
    - [σp]: two domain regions whose target prefixes stand one under the
      other, [R3.ε] and [R3.(K,1)]: well formed, a relocation, and two
      positions of different domain regions meet ([exrl_prefix_overlap]).
      Such a [σ] is not prefix-separated, and def:locsubst gives it no
      action on allocation environments. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Syntax Envs Names Subst LocAction CallSplit Relocation Results.Subst
  Results.Relocation.

Local Ltac dec := apply (bool_decide_unpack _); reflexivity.

Module ExReloc.
  Definition La := MkAtom 0.
  Definition Lb := MkAtom 1.
  Definition Lc := MkAtom 2.
  Definition Ld := MkAtom 3.
  Definition R1 := MkRegion 1.
  Definition R2 := MkRegion 2.
  Definition R3 := MkRegion 3.
  Definition R4 := MkRegion 4.
  Definition K := MkCon 0.
  Definition k0 := MkKey K 1.
  Definition k1 := MkKey K 2.
  Definition lc (L : Atom) (R : Region) (π : Path) : Loc := MkLoc L (MkPos R π).

  Definition σs : LocSubst := MkLS [(La, R1); (Lb, R1)] [lc Lc R3 [k0]; lc Ld R3 [k0]].
  Definition σr : LocSubst := MkLS [(La, R1); (Lb, R2)] [lc Lc R3 []; lc Ld R4 []].
  Definition σn : LocSubst := MkLS [(La, R1); (Lb, R2)] [lc Lc R3 []; lc Lc R3 []].
  Definition σp : LocSubst := MkLS [(La, R1); (Lb, R2)] [lc Lc R3 []; lc Ld R3 [k0]].
End ExReloc.
Import ExReloc.

(** Well-formedness of a two-root substitution, by cases on the indices. *)
Local Ltac lswf2 :=
  split_and!; [done|dec| |];
  intros [|[|i]] [|[|k]] ri rk ti tk Hi Hk Hti Htk Heq; simpl in *; simplify_eq; done.

Lemma exrl_s_wf : LSWF σs. Proof. lswf2. Qed.
Lemma exrl_r_wf : LSWF σr. Proof. lswf2. Qed.
Lemma exrl_n_wf : LSWF σn. Proof. lswf2. Qed.
Lemma exrl_p_wf : LSWF σp. Proof. lswf2. Qed.

(** Two roots at [R1]: each root's atom by its own target, a non-root atom
    kept, every residual path beneath [R3.(K,1)]. *)
Theorem exrl_shared_prefix :
  ls_loc σs (lc La R1 [k1]) = lc Lc R3 [k0; k1] ∧ ls_loc σs (lc Lb R1 []) = lc Ld R3 [k0] ∧
  ls_loc σs (lc Lc R1 [k1; k1]) = lc Lc R3 [k0; k1; k1] ∧ ls_posact σs (MkPos R1 [k1]) = MkPos R3 [k0; k1].
Proof. unfold lc.
  split_and!.
  - by rewrite (ls_loc_root σs exrl_s_wf 0 La R1 (lc Lc R3 [k0]) [k1]).
  - by rewrite (ls_loc_root σs exrl_s_wf 1 Lb R1 (lc Ld R3 [k0]) []).
  - rewrite (ls_loc_fixed_atom σs exrl_s_wf 0 La R1 (lc Lc R3 [k0]) Lc [k1; k1]); [done|done|done|].
    intros [|[|k]] Hk; simpl in Hk; simplify_eq.
  - unfold ls_posact. cbn [pos_region pos_path]. by rewrite (ls_pos_spec σs exrl_s_wf 0 La R1 (lc Lc R3 [k0])).
Qed.

(** [La] is distinguished at [R1]; at the domain region [R2] it is kept
    (and moved with [R2]); at [R3], no domain region, it is fixed. *)
Theorem exrl_region_relative :
  ls_loc σr (lc La R1 [k1]) = lc Lc R3 [k1] ∧ ls_loc σr (lc La R2 [k1]) = lc La R4 [k1] ∧
  ls_loc σr (lc La R3 [k1]) = lc La R3 [k1].
Proof. unfold lc.
  split_and!.
  - by rewrite (ls_loc_root σr exrl_r_wf 0 La R1 (lc Lc R3 []) [k1]).
  - rewrite (ls_loc_fixed_atom σr exrl_r_wf 1 Lb R2 (lc Ld R4 []) La [k1]); [done|done|done|].
    intros [|[|k]] Hk; simpl in Hk; simplify_eq.
  - apply ls_loc_other. intros q Hq. simpl in Hq. rewrite !elem_of_cons, elem_of_nil in Hq.
    destruct Hq as [->|[->|[]]]; simpl; discriminate.
Qed.

(** Without the roots' atoms among the target atoms, [σr]'s action is no
    relocation: the moved atom [La] at [R2] stays [La], no target's atom. *)
Theorem exrl_TA_needs_roots :
  ¬ IsRelocation (ls_loc σr) (ls_posact σr) (ls_MA σr) (λ a, ∃ t, t ∈ ls_targets σr ∧ loc_atom t = a) (ls_MR σr).
Proof.
  intros HR. assert (Hm : ls_MA σr (loc_atom (lc La R2 []))) by (unfold ls_MA; dec).
  pose proof (rel_tgt _ _ _ _ _ HR _ Hm) as (t & Ht & Ha).
  unfold lc in Ha. rewrite (ls_loc_fixed_atom σr exrl_r_wf 1 Lb R2 (lc Ld R4 []) La []) in Ha; [|done|done|].
  - simpl in Ht. rewrite !elem_of_cons, elem_of_nil in Ht. destruct Ht as [->|[->|[]]]; simpl in Ha; discriminate.
  - intros [|[|k]] Hk; simpl in Hk; simplify_eq.
Qed.

(** And with them it is one, as for every [σ]. *)
Theorem exrl_relocation_r : IsRelocation (ls_loc σr) (ls_posact σr) (ls_MA σr) (ls_TA σr) (ls_MR σr).
Proof. apply ls_relocation_wf, exrl_r_wf. Qed.

(** Two roots, one target location. *)
Lemma exrl_n_images : ls_loc σn (lc La R1 []) = lc Lc R3 [] ∧ ls_loc σn (lc Lb R2 []) = lc Lc R3 [].
Proof. unfold lc.
  split.
  - by rewrite (ls_loc_root σn exrl_n_wf 0 La R1 (lc Lc R3 []) []).
  - by rewrite (ls_loc_root σn exrl_n_wf 1 Lb R2 (lc Lc R3 []) []).
Qed.

Theorem exrl_not_injective : ¬ Inj eq eq (ls_loc σn).
Proof.
  intros Hinj. destruct exrl_n_images as [H1 H2]. rewrite <-H2 in H1. apply Hinj in H1. discriminate.
Qed.

(** A moved location lands on a location the action fixes. *)
Theorem exrl_lands_on_fixed : ls_loc σn (lc Lc R3 []) = lc Lc R3 [] ∧ ls_loc σn (lc La R1 []) = lc Lc R3 [].
Proof. unfold lc.
  split; [|apply exrl_n_images].
  apply ls_loc_other. intros q Hq. simpl in Hq. rewrite !elem_of_cons, elem_of_nil in Hq.
  destruct Hq as [->|[->|[]]]; simpl; discriminate.
Qed.

(** A set image identifies the two: three members become one. *)
Theorem exrl_set_collision :
  ls_locset σn {[lc La R1 []; lc Lb R2 []; lc Lc R3 []]} = {[lc Lc R3 []]}.
Proof.
  destruct exrl_lands_on_fixed as [H3 _]. destruct exrl_n_images as [H1 H2].
  unfold ls_locset. rewrite !set_map_union_L, !set_map_singleton_L, H1, H2, H3. set_solver.
Qed.

(** A relocation that is not a bijective renaming. *)
Theorem exrl_relocation_not_bijection :
  IsRelocation (ls_loc σn) (ls_posact σn) (ls_MA σn) (ls_TA σn) (ls_MR σn) ∧ ¬ Inj eq eq (ls_loc σn).
Proof. split; [apply ls_relocation_wf, exrl_n_wf|apply exrl_not_injective]. Qed.

(** Nested target prefixes: [R1.(K,1)] and [R2.ε] meet at [R3.(K,1)]. *)
Theorem exrl_prefix_overlap :
  IsRelocation (ls_loc σp) (ls_posact σp) (ls_MA σp) (ls_TA σp) (ls_MR σp) ∧
  ls_posact σp (MkPos R1 [k0]) = MkPos R3 [k0] ∧ ls_posact σp (MkPos R2 []) = MkPos R3 [k0] ∧
  ls_loc σp (lc La R1 [k0]) = lc Lc R3 [k0] ∧ ls_loc σp (lc Lb R2 []) = lc Ld R3 [k0].
Proof. unfold lc.
  split_and!.
  - apply ls_relocation_wf, exrl_p_wf.
  - unfold ls_posact. cbn [pos_region pos_path]. by rewrite (ls_pos_spec σp exrl_p_wf 0 La R1 (lc Lc R3 [])).
  - unfold ls_posact. cbn [pos_region pos_path]. by rewrite (ls_pos_spec σp exrl_p_wf 1 Lb R2 (lc Ld R3 [k0])).
  - by rewrite (ls_loc_root σp exrl_p_wf 0 La R1 (lc Lc R3 []) [k0]).
  - by rewrite (ls_loc_root σp exrl_p_wf 1 Lb R2 (lc Ld R3 [k0]) []).
Qed.

(** The relocation acts on a term as [σ] does: the [letloc] binder, its
    location expression and the body's value all move. *)
Theorem exrl_term :
  ls_expr σs (ELetLoc (lc La R1 []) (LAdvTags (lc Lb R1 [k1]) K) (EVal (VLoc (lc La R1 [k1])))) =
  ELetLoc (lc Lc R3 [k0]) (LAdvTags (lc Ld R3 [k0; k1]) K) (EVal (VLoc (lc Lc R3 [k0; k1]))) ∧
  ls_expr σs (EVal (VLoc (lc La R1 []))) = lm_expr (ls_loc σs) (EVal (VLoc (lc La R1 []))).
Proof. unfold lc.
  split; [|apply ls_expr_lm]. cbn [ls_expr ls_le ls_val].
  rewrite (ls_loc_root σs exrl_s_wf 0 La R1 (lc Lc R3 [k0]) []), (ls_loc_root σs exrl_s_wf 1 Lb R1 (lc Ld R3 [k0]) [k1]),
    (ls_loc_root σs exrl_s_wf 0 La R1 (lc Lc R3 [k0]) [k1]); done.
Qed.
