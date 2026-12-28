(** * Helpers for the source program examples' runs

    Used by [Examples.TreeNode] and [Examples.Copy]: runs written as explicit
    traces of configurations, a contraction given up to computation, and
    freshness for a transition checked against the location map entry by
    entry. No program claim is made here. *)

From stdpp Require Import prelude gmap relations.
From SoCal Require Import Base Regions Cursors Store Syntax Names Envs Rename Subst Prepare Dynamic
  Results.WorldAdequacy Examples.Foundations.

(** ** Runs as explicit traces *)

(** Consecutive elements related by [R]. *)
Fixpoint RunChain {A} (R : relation A) (l : list A) : Prop :=
  match l with
  | x :: ((y :: _) as l') => R x y ∧ RunChain R l'
  | _ => True
  end.

(** Every element of a chain is reachable from its head. *)
Lemma chain_reach {A} (R : relation A) x l : RunChain R (x :: l) → Forall (rtc R x) (x :: l).
Proof.
  revert x. induction l as [|y l IH]; intros x Hc.
  - repeat constructor.
  - destruct Hc as [Hxy Hc]. constructor; [apply rtc_refl|].
    eapply Forall_impl; [exact (IH y Hc)|]. intros z Hz. by eapply rtc_l.
Qed.

(** A chain is a run of [length − 1] steps from its head to its last element. *)
Lemma chain_nsteps {A} (R : relation A) x l y : RunChain R (x :: l) → last (x :: l) = Some y →
  nsteps R (length l) x y.
Proof.
  revert x. induction l as [|z l IH]; intros x Hc Hl.
  - simpl in Hl. injection Hl as <-. apply nsteps_O.
  - destruct Hc as [Hxz Hc]. simpl. eapply nsteps_l; [exact Hxz|]. apply IH; [exact Hc|].
    rewrite <-Hl. destruct l; reflexivity.
Qed.

(** ** A contraction, its map and reduct given up to computation *)

Lemma bs_conv DD FD Θ S M E r Θ' S' M' r' M'' r'' :
  BasicStep DD FD Θ S M E r Θ' S' M' r' → M' = M'' → r' = r'' → BasicStep DD FD Θ S M E r Θ' S' M'' r''.
Proof. by intros H -> ->. Qed.

(** ** Freshness for a transition, component by component *)

Lemma fft_intro Θ S M E r FD a :
  a ∉ store_names S → a ∉ menv_names M → a ∉ expr_names (fill E r) → a ∉ fundecls_names FD →
  (∀ R, a = NRegion R → Θ !! R = None) → FreshForTransition Θ S M E r FD a.
Proof.
  intros H1 H2 H3 H4 H5. split.
  - unfold Fresh, transition_names. rewrite !elem_of_app. intuition.
  - intros R HR. apply not_elem_of_dom. by apply H5.
Qed.

(** The location map's names, one inserted entry at a time. *)
Lemma menv_fresh_insert (M : MEnv) k c a : a ∉ menv_names M → a ∉ loc_names k → a ∉ menv_names (<[k := c]> M).
Proof. intros H1 H2 [?|?]%menv_names_insert_sub; done. Qed.

Lemma menv_fresh_union (M1 M2 : MEnv) a : a ∉ menv_names M1 → a ∉ menv_names M2 → a ∉ menv_names (M1 ∪ M2).
Proof. intros H1 H2 [?|?]%menv_names_union_sub; done. Qed.

(** Freshness of a picked name: the store, the expression and the
    declarations by evaluation; the map entry by entry, down to its
    unfolded base, which is evaluated. *)
Ltac menv_fresh :=
  repeat lazymatch goal with
    | |- _ ∉ menv_names (<[_ := _]> _) => apply menv_fresh_insert; [|by_decide]
    | |- _ ∉ menv_names (_ ∪ _) => apply menv_fresh_union
    end;
  by_decide.

Ltac fft :=
  apply fft_intro;
  [ by_decide | menv_fresh | by_decide | by_decide | intros ?R ?HR; first [discriminate HR | injection HR as <-; reflexivity] ].
