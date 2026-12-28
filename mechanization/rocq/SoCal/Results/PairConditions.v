(** * lem:pair-conditions and the core's two target conditions

    lem:preservation-core reads two conditions on the target set [N_tgt]
    (core:bound, core:callout) and descends them through a [let] layer by
    lem:pair-conditions's items 2 and 3, read at T-Let's second premise
    (Lean [Results/PairConditions.lean], [lem_pair_conditions_let]).

    - [app_outs]: the output atom of every application standing in an
      expression, the last location's atom of each [EApp] (Lean
      [Expr.appOuts]). Only the output atom: the output family is not
      quantified. [app_outs_names]: each occurs in the expression.
    - [CoreBound], [CoreCallout]: core:bound (every location of [N_tgt]
      built on an atom a [letloc] or a [case]-clause annotation of [e]
      binds, i.e. on an atom of [ab e], stands in [N_o]) and core:callout
      (every location of [N_tgt] built on the output atom of an
      application standing in [e] stands in [N_o]).
    - [lem_pair_conditions_census]: item 1, the census ([pending_census]) and
      its freshness consequence through [lem_env_in_config].
    - [lem_pair_conditions_let]: at a valid, clause-complete T-Let node
      whose subject [let x = e₁ in e₂] is under def:singlybound, with
      [mid] the rule's intermediate triple (the first premise's output and
      the second premise's input), every location of [N_o] built on an
      atom [e₁] binds is in [ac_N mid] (item 2: the census at the second
      premise and the uniqueness clause), and every location of [N_o]
      built on an atom occurring in [e₁] is in [ac_N mid] (item 3, in
      Lean's stronger form: the census and the main-expression scope
      clause). [lem_pair_conditions_let_callout]: item 3 as the source
      states it, at an application's output atom.
    - [core_conditions_let]: core:bound and core:callout at the T-Let
      give the same two conditions at the first premise, against its
      output [mid] (the census does not make pending sets monotone; the
      transfer reads only the locations the conditions name). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Syntax Results.Syntax Names Results.Names Envs Results.Envs Deriv
  Results.Deriv Typing Results.Typing Admission Results.Admission Results.AllocDomain Results.Inversion
  Results.PendingOut Coherent Results.EnvInConfig Results.OutputAtoms.

(** ** The output atoms of the applications standing in an expression *)

Fixpoint app_outs (e : Expr) : list Atom :=
  match e with
  | EApp _ locs _ => match last locs with Some l => [loc_atom l] | None => [] end
  | ELet _ _ e1 e2 => app_outs e1 ++ app_outs e2
  | ELetLoc _ _ e | ELetRegion _ _ e => app_outs e
  | ECase _ pats => mjoin (List.map pat_app_outs pats)
  | _ => []
  end
with pat_app_outs (p : Pat) : list Atom := match p with PClause _ _ e => app_outs e end.

Lemma app_outs_app fn locs vs l : last locs = Some l → app_outs (EApp fn locs vs) = [loc_atom l].
Proof. intros Hl. simpl. by rewrite Hl. Qed.

Lemma app_outs_let x t e1 e2 : app_outs (ELet x t e1 e2) = app_outs e1 ++ app_outs e2.
Proof. done. Qed.

(** Every output atom occurs in the expression. *)
Lemma app_outs_names e a : a ∈ app_outs e → NAtom a ∈ expr_names e.
Proof.
  revert a. induction e using Expr_ind' with
    (Q := λ p, ∀ a, a ∈ pat_app_outs p → NAtom a ∈ pat_names p);
    cbn [expr_names pat_names app_outs pat_app_outs]; intros a Ha; try by apply not_elem_of_nil in Ha.
  - (* EApp *) destruct (last locs) as [l|] eqn:Hl; [|by apply not_elem_of_nil in Ha].
    apply elem_of_list_singleton in Ha as ->. right. rewrite elem_of_app. left.
    apply elem_of_list_join. exists (loc_names l). split; [by left|].
    apply elem_of_list_fmap. exists l. split; [done|].
    apply elem_of_list_lookup_2 with (Init.Nat.pred (length locs)). by rewrite <-last_lookup.
  - right. rewrite !elem_of_app. apply elem_of_app in Ha as [Ha|Ha]; [right; left; auto|right; right; auto].
  - rewrite !elem_of_app. right; right; auto.
  - right. auto.
  - rewrite elem_of_app. right. apply elem_of_mjoin_map in Ha as (p & Hp & Ha).
    apply elem_of_mjoin_map. exists p. split; [done|]. rewrite Forall_forall in H. by apply H.
  - rewrite elem_of_app. right. auto.
Qed.

(** ** core:bound and core:callout *)

Definition CoreBound (Ntgt : LocSet) (e : Expr) (Ωo : AlCtx) : Prop :=
  ∀ x, x ∈ Ntgt → loc_atom x ∈ ab e → x ∈ ac_N Ωo.

Definition CoreCallout (Ntgt : LocSet) (e : Expr) (Ωo : AlCtx) : Prop :=
  ∀ x, x ∈ Ntgt → loc_atom x ∈ app_outs e → x ∈ ac_N Ωo.

(** ** def:singlybound's two clauses at a [let] *)

Lemma sb_ab_NoDup e FD Lb Rb : SinglyBoundAgainst e FD Lb Rb → NoDup (ab e).
Proof. intros (Hnd & _). unfold sb_atoms in Hnd. by apply NoDup_app in Hnd as (? & _). Qed.

Lemma sb_let_disjoint x t e1 e2 FD Lb Rb a :
  SinglyBoundAgainst (ELet x t e1 e2) FD Lb Rb → a ∈ ab e1 → a ∈ ab e2 → False.
Proof.
  intros Hsb H1 H2. pose proof (sb_ab_NoDup _ _ _ _ Hsb) as Hnd. rewrite ab_let in Hnd.
  apply NoDup_app in Hnd as (_ & Hdis & _). exact (Hdis a H1 H2).
Qed.

(** An atom [e₂] binds occurs nowhere in [e₁] (main-expression scope). *)
Lemma sb_let_scope x t e1 e2 FD Lb Rb a :
  SinglyBoundAgainst (ELet x t e1 e2) FD Lb Rb → a ∈ ab e2 → NAtom a ∉ expr_names e1.
Proof.
  intros (_ & _ & Hms & _) Ha Hin.
  apply elem_of_atoms_of in Ha.
  destruct (binders_sites e2 (NAtom a) Ha ltac:(done)) as (bd & o & Hs).
  apply (Hms (NAtom a) bd (NVar x :: lty_names t ++ expr_names e1 ++ o)).
  - cbn [sites]. apply elem_of_app. right. apply elem_of_list_fmap.
    exists (NAtom a, bd, o). split; [|done]. unfold site_out. cbn [fst snd]. rewrite app_nil_r. by rewrite <-?app_assoc.
  - right. rewrite !elem_of_app. right. by left.
Qed.

(** ** lem:pair-conditions: item 1 (the census), and items 2 and 3 at T-Let's second premise *)

Section pair.
  Context {DD : Decls} {FD : list FunDecl}.

  (** Item 1: every location of [N_o] is one [N] holds or stands on an atom
      the subject binds (the census); consequently, the six environments
      being contained, an atom fresh for [S;M;e] and the declarations
      supports no location of [N_o]. *)
  Theorem lem_pair_conditions_census t Θ G Ω e τ̂ Ωo S M a :
    TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ̂ Ωo) →
    (∀ l, l ∈ ac_N Ωo → l ∈ ac_N Ω ∨ loc_atom l ∈ ab e) ∧
    (Grounded G Ω M e FD → FreshTr S M e FD (NAtom a) → ∀ l, l ∈ ac_N Ωo → loc_atom l ≠ a).
  Proof.
    intros Hv Hcc Hc. pose proof (pending_census (DD := DD) (FD := FD) t Hv Hcc) as Hcen. rewrite Hc in Hcen.
    simpl in Hcen. split; [exact Hcen|]. intros Hg Hf l Hl Ha. subst a.
    destruct (Hcen l Hl) as [HN|Hb].
    - apply (lem_env_in_config G Ω S M e FD (NAtom (loc_atom l)) Hg ltac:(done) Hf).
      do 4 right. left. apply elem_of_locset_names. exists l. split; [done|]. by apply atom_loc_names.
    - apply FreshTr_parts in Hf as (_ & _ & He & _). apply He, expr_binders_names. by apply elem_of_atoms_of.
  Qed.

  Theorem lem_pair_conditions_let t Θ Γ Σ C Ω x t1 e1 e2 τ̂ Ωo Lb Rb :
    TValid DD FD t → ClauseComplete t →
    tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 e1 e2) τ̂ Ωo) →
    SinglyBoundAgainst (ELet x t1 e1 e2) FD Lb Rb →
    ∃ mid k0 k1,
      t = RNode (MkTLabel (RLet mid) (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 e1 e2) τ̂ Ωo))) [k0; k1] ∧
      (* item 2: a location on an atom e₁ binds *)
      (∀ l, l ∈ ac_N Ωo → loc_atom l ∈ ab e1 → l ∈ ac_N mid) ∧
      (* item 3 (stronger, as Lean states it): a location on an atom occurring in e₁ *)
      (∀ l, l ∈ ac_N Ωo → NAtom (loc_atom l) ∈ expr_names e1 → l ∈ ac_N mid).
  Proof.
    intros Hv Hcc Hc Hsb.
    destruct (tinv_let (DD := DD) (FD := FD) t Θ Γ Σ C Ω x t1 e1 e2 τ̂ Ωo Hv Hc)
      as (mid & k0 & k1 & -> & _ & Hv1 & _ & H1).
    assert (Hcc1 : ClauseComplete k1) by (by apply (ClauseComplete_child _ _ 1 k1 Hcc)).
    pose proof (pending_census (DD := DD) (FD := FD) k1 Hv1 Hcc1) as Hcen.
    destruct (prem_census _ _ _ _ _ _ _ _ _ H1 Hcen) as (N0 & <- & Hcs).
    exists mid, k0, k1. split_and!; [done| |].
    - intros l Hl Ha. destruct (Hcs l Hl) as [|Hb]; [done|]. exfalso. exact (sb_let_disjoint _ _ _ _ _ _ _ _ Hsb Ha Hb).
    - intros l Hl Ha. destruct (Hcs l Hl) as [|Hb]; [done|]. exfalso. exact (sb_let_scope _ _ _ _ _ _ _ _ Hsb Hb Ha).
  Qed.

  (** Item 3 as the source states it: the output atom of an application
      standing in [e₁]. *)
  Corollary lem_pair_conditions_let_callout t Θ Γ Σ C Ω x t1 e1 e2 τ̂ Ωo Lb Rb :
    TValid DD FD t → ClauseComplete t →
    tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 e1 e2) τ̂ Ωo) →
    SinglyBoundAgainst (ELet x t1 e1 e2) FD Lb Rb →
    ∃ mid k0 k1,
      t = RNode (MkTLabel (RLet mid) (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 e1 e2) τ̂ Ωo))) [k0; k1] ∧
      ∀ l, l ∈ ac_N Ωo → loc_atom l ∈ app_outs e1 → l ∈ ac_N mid.
  Proof.
    intros Hv Hcc Hc Hsb. destruct (lem_pair_conditions_let t Θ Γ Σ C Ω x t1 e1 e2 τ̂ Ωo Lb Rb Hv Hcc Hc Hsb)
      as (mid & k0 & k1 & Ht & _ & H3).
    exists mid, k0, k1. split; [done|]. intros l Hl Ha. by apply H3, app_outs_names.
  Qed.

  (** core:bound and core:callout descend to the first premise, against its
      output [mid], for the same target set. *)
  Theorem core_conditions_let t Θ Γ Σ C Ω x t1 e1 e2 τ̂ Ωo Lb Rb Ntgt :
    TValid DD FD t → ClauseComplete t →
    tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 e1 e2) τ̂ Ωo) →
    SinglyBoundAgainst (ELet x t1 e1 e2) FD Lb Rb →
    CoreBound Ntgt (ELet x t1 e1 e2) Ωo → CoreCallout Ntgt (ELet x t1 e1 e2) Ωo →
    ∃ mid k0 k1,
      t = RNode (MkTLabel (RLet mid) (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 e1 e2) τ̂ Ωo))) [k0; k1] ∧
      CoreBound Ntgt e1 mid ∧ CoreCallout Ntgt e1 mid.
  Proof.
    intros Hv Hcc Hc Hsb Hb Hco.
    destruct (lem_pair_conditions_let t Θ Γ Σ C Ω x t1 e1 e2 τ̂ Ωo Lb Rb Hv Hcc Hc Hsb)
      as (mid & k0 & k1 & Ht & H2 & H3).
    exists mid, k0, k1. split_and!; [done| |].
    - intros l Hl Ha. apply H2; [|done]. apply Hb; [done|]. rewrite ab_let. apply elem_of_app. by left.
    - intros l Hl Ha. apply H3; [|by apply app_outs_names]. apply Hco; [done|]. rewrite app_outs_let.
      apply elem_of_app. by left.
  Qed.
End pair.
