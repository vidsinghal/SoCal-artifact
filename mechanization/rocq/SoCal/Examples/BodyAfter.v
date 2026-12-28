(** * lem:body-after: examples

    Labels as in [Examples.BodyLocalRegions].

    - [exba_letloc_bound] (complete application of [lem_body_after] at
      [Examples.ResultRoot]'s T-FunctionDef derivation of [h], whose body
      is [Examples.Typing]'s builder): the After node at body address
      [[1;0;0;1]] has argument [Tree@L₂^{R_b}]; [L₂] is not the result atom
      [L_b], and the theorem's other alternative holds: the
      T-LetLoc-Advance-Tags occurrence at body address [[1;0]] binds [L₂],
      and [L₂] is a [letloc] binder of the body expression. The parameter
      atom [L_x] is not ([expr_letlocs] counts [letloc] binders only).
      The writer is exhibited directly: the [Leaf L₂^{R_b}] at body address
      [[1;0;0;0]], which requires [L₂^{R_b}] pending ([WriterIn], the
      relation [body_after_core] returns).
    - [exba_result_atom] (complete application of [body_after_core] at
      [Examples.BodyLocalRegions.ta], read from T-FunctionDef's bootstrap
      inputs for a result [Tree@L_b^{R_b}]): the After argument is the
      result location [L_b^{R_b}] itself, written by the [Leaf] at [[0]],
      in the root's pending set. [ta] is not a T-FunctionDef body
      ([ta_not_body]): its output allocation environment is [{R_b ↦
      F_{L_q}}]. No T-FunctionDef derivation with an After on its result
      atom is exhibited; whether one exists is not settled here.
    - [exba_unclosed] (counterexample, clause-completeness): at
      [Examples.BodyLocalRegions.tun], whose root has [U = N = ∅], the After
      argument [L_z^{R_z}] is in no root set and no [letloc] occurrence binds
      [L_z]: the clause-less case put it into [U]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Decide
  Names Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Chains Results.Chains Typing Results.Typing
  Results.AllocDomain Results.OutputAtoms Flow Results.Flow Results.ClaimFlow Results.Nursery Coherent Results.Coherent
  Results.BinderScope Results.BodyLocalRegions Results.BodyAfter
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.BodyLocalRegions.
From SoCal Require Examples.ResultRoot.

Lemma ResultRoot_body_cc : ∀ k, subtree_at ResultRoot.tfun_h [0] = Some k → ClauseComplete k.
Proof. intros k Hk. exact (ClauseComplete_subtree _ _ _ ResultRoot.cc_tfun_h Hk). Qed.

Example exba_letloc_bound :
  label_at ResultRoot.tfun_h [0; 1; 0; 0; 1] = Some (rlabel ResultRoot.h5) ∧ lrule (rlabel ResultRoot.h5) = RAfter ∧
  (∃ Θk Gk Ωk e0 τk Ωk' l t', lconcl (rlabel ResultRoot.h5) = JExp (MkEJ Θk Gk Ωk (ELetLoc l (LAfter t') e0) τk Ωk') ∧
     lty_loc t' = lr L2 ∧
     (loc_atom (lty_loc t') = loc_atom (lty_loc (sch_res (fd_scheme ResultRoot.fd_h))) ∨
      ((∃ q labq ρ, label_at ResultRoot.tfun_h (0 :: q) = Some labq ∧ letloc_bind labq = Some (loc_atom (lty_loc t'), ρ)) ∧
       loc_atom (lty_loc t') ∈ expr_letlocs (fd_body ResultRoot.fd_h)))) ∧
  L2 ≠ Lb ∧
  label_at ResultRoot.tfun_h [0; 1; 0] = Some (rlabel ResultRoot.h3) ∧ letloc_bind (rlabel ResultRoot.h3) = Some (L2, pR) ∧
  L2 ∈ expr_letlocs (fd_body ResultRoot.fd_h) ∧ MkAtom 91 ∉ expr_letlocs (fd_body ResultRoot.fd_h) ∧
  WriterIn ResultRoot.h1 (lr L2) ∧ label_at ResultRoot.h1 [1; 0; 0; 0] = Some (rlabel ResultRoot.h4leaf).
Proof.
  split_and!; [reflexivity|reflexivity| |done|reflexivity|reflexivity|by_decide|by_decide| |reflexivity].
  - destruct (lem_body_after ResultRoot.tfun_h _ ResultRoot.fd_h ResultRoot.valid_tfun_h eq_refl ResultRoot_body_cc
      [1; 0; 0; 1] _ eq_refl eq_refl) as (Θk & Gk & Ωk & e0 & τk & Ωk' & l & t' & Hc & H).
    exists Θk, Gk, Ωk, e0, τk, Ωk', l, t'. split_and!; [exact Hc| |exact H].
    cbv [ResultRoot.h5 rlabel lconcl e5] in Hc. by injection Hc as _ _ _ _ <- _ _ _.
  - exists [1; 0; 0; 0], (rlabel ResultRoot.h4leaf). split; [reflexivity|].
    cbv [DestReq rlabel ResultRoot.h4leaf leaf lrule lconcl ej_t ej_in ac_N lty_loc Ω3]. split; [done|].
    unfold N3. set_solver.
Qed.

(** The core at [ta]: the argument is the result location. *)
Example exba_result_atom :
  label_at ta [1; 0] = Some (rlabel ta_after) ∧
  (∃ Θk Gk Ωk e0 τk Ωk' l t', lconcl (rlabel ta_after) = JExp (MkEJ Θk Gk Ωk (ELetLoc l (LAfter t') e0) τk Ωk') ∧
     lty_loc t' = lr Lb ∧ WriterIn ta (lr Lb) ∧ lr Lb ∈ N0 ∧ loc_atom (lr Lb) = Lb) ∧
  label_at ta [0] = Some (rlabel ta_leafb) ∧ DestReq (rlabel ta_leafb) (lr Lb) ∧
  ¬ StartedOnly DD Θb Rb Lb (ac_A ΩA3).
Proof.
  assert (HN : ∀ x, x ∈ N0 → loc_atom x = Lb) by (intros x Hx; unfold N0 in Hx; set_unfold in Hx; by destruct Hx as [->| ->]).
  split_and!; [reflexivity| |reflexivity| |apply ta_not_body].
  - destruct (body_after_core ta _ _ _ _ _ _ _ Lb valid_ta cc_ta eq_refl HN [1; 0] _ eq_refl eq_refl)
      as (Θk & Gk & Ωk & e0 & τk & Ωk' & l & t' & Hc & Hw & _).
    cbv [ta_after rlabel lconcl eA3] in Hc. injection Hc as <- <- <- <- <- <- <- <-.
    exists Θb, (MkTyCtx ΓA1 ΣA1 ∅), ΩA1, eA4, tT, ΩA3, (lr Lq), tT. split_and!; [reflexivity|reflexivity|exact Hw| |done].
    unfold N0. set_solver.
  - simpl. split; [done|]. unfold N0. set_solver.
Qed.

(** The counterexample: without clause-completeness. *)
Lemma tun_no_binder : AllNodes (λ lab, ∀ ρ, letloc_bind lab ≠ Some (Lz, ρ)) tun.
Proof.
  unfold tun, tun_case, tun_after, tun_let2, tun_mkp, tun_y, leaf.
  repeat match goal with
  | |- AllNodes _ (RNode _ _) => apply AllNodes_node; split; [intros ?ρ ?H; cbv [letloc_bind is_letloc_rule lrule lconcl] in H;
                                    simpl in H; simplify_eq|]
  | |- Forall _ _ => constructor
  end.
Qed.

Example exba_unclosed :
  TValid DD [] tun ∧ ¬ ClauseComplete tun ∧ tconcl tun = JExp (MkEJ Θu (MkTyCtx Γu0 Σu0 ∅) (MkAlCtx ∅ ∅ ∅) eU1 (MkLTy P lz) Ωuf) ∧
  label_at tun [1] = Some (rlabel tun_after) ∧ lrule (rlabel tun_after) = RAfter ∧
  lconcl (rlabel tun_after) = JExp (MkEJ Θu (MkTyCtx Γu1 Σu1 ∅) Ωum (ELetLoc lv (LAfter (MkLTy P lz)) eU3) (MkLTy P lz) Ωuf) ∧
  lz ∈ ac_U Ωum ∧
  ¬ (lz ∈ (∅ : LocSet) ∨ ∃ q labq ρ, label_at tun q = Some labq ∧ letloc_bind labq = Some (loc_atom lz, ρ)).
Proof.
  split_and!; [apply valid_tun|apply tun_not_cc|reflexivity|reflexivity|reflexivity|reflexivity|simpl; set_solver|].
  intros [H|(q & labq & ρ & Hq & Hb)]; [set_solver|]. exact (tun_no_binder q labq Hq ρ Hb).
Qed.
