(** * The statement shapes of the example claims

    Each claim of a canonical example
    ([mechanization/examples/programs/<ID>.claims.json], format in
    [mechanization/examples/programs/FORMAT.md]) has a kind; for each kind
    this module gives one proposition about a program [P], its bootstrap [b]
    and the claim's expected data. The generated module
    [SoCal.Examples.Programs.Claims] checks every linked Rocq theorem against
    the shape of its claim, applied to the generated program and the claims
    file's data: a theorem about another program, another result or another
    store fails there.

    - [ClaimAdmission P b]: [P] is admitted at [b].
    - [ClaimUntypableEvery P]: rejection, for every bootstrap: no T-Program
      derivation.
    - [ClaimRun P b evs]: from the initial configuration at [Θ_{P;b}], the
      program reaches [locval(L_b^{R_b})], and the final store's events at
      [R_b] are [evs] in write order; the number of steps is not stated.
    - [ClaimRunSteps P b n evs]: the same, in exactly [n] steps.
    - [ClaimReadBack P b v]: some run reaches [locval(L_b^{R_b})] and a
      VWF-Data derivation of [τ_b] from the zero cursor at [R_b.ε] over its
      final store reads [v] ([vt_value]: the tag at the root applied to the
      values of its children, factored premises first).
    - [ClaimExec P b evs v], [ClaimExecSteps P b n evs v]: one execution with
      its result: a run (in exactly [n] steps for [ClaimExecSteps]) to
      [locval(L_b^{R_b})] whose final store has the events [evs] at [R_b] and
      reads [v], both of that one final configuration. [ClaimRun]/
      [ClaimRunSteps] and [ClaimReadBack] each choose their own final
      configuration, so a pair of them does not say this; they are for
      standalone facts.
    - [ClaimTypeSafety P b]: thm:type-safety's conclusion at [Θ_{P;b}]
      ([TypeSafeAt]). *)

From stdpp Require Import prelude relations.
From SoCal Require Import Base Regions Cursors Layout Store Syntax Dynamic Admission Traversal
  Results.PermSafety.

Definition ClaimAdmission (P : Top) (b : Boot) : Prop := IsAdmitted P b.

Definition ClaimUntypableEvery (P : Top) : Prop := ∀ b Θ t τ̂ Ω', ¬ ProgDeriv P b Θ t τ̂ Ω'.

(** The events of a store at the bootstrap region, in write order. *)
Definition at_boot (b : Boot) (S : Store) : Store :=
  filter (λ ev : Event, pos_region (addr_pos ev.1) = b_reg b) S.

(** The result expression, [locval(L_b^{R_b})]. *)
Definition result_expr (b : Boot) : Expr := EVal (VLoc (loc_root (b_atom b) (b_reg b))).

Definition ClaimRun (P : Top) (b : Boot) (evs : Store) : Prop :=
  ∃ Θ c, program_theta P b = Some Θ ∧ Steps (top_decls P) (top_funs P) (init_cfg P b Θ) c ∧
    cf_expr c = result_expr b ∧ at_boot b (cf_store c) = evs.

Definition ClaimRunSteps (P : Top) (b : Boot) (n : nat) (evs : Store) : Prop :=
  ∃ Θ c, program_theta P b = Some Θ ∧ nsteps (Step (top_decls P) (top_funs P)) n (init_cfg P b Θ) c ∧
    cf_expr c = result_expr b ∧ at_boot b (cf_store c) = evs.

(** A value read back: a constructor applied to the values of its fields. *)
Inductive RVal := RVNode (K : Con) (fields : list RVal).

Fixpoint vt_value (t : vtree) : RVal :=
  match t with VNode r kids => RVNode (vi_con r) (List.map vt_value kids) end.

Definition ClaimReadBack (P : Top) (b : Boot) (v : RVal) : Prop :=
  ∃ Θ c t c', program_theta P b = Some Θ ∧ Steps (top_decls P) (top_funs P) (init_cfg P b Θ) c ∧
    cf_expr c = result_expr b ∧ Valid (top_decls P) (cf_store c) t ∧
    vconcl t = VJ (MkPos (b_reg b) []) (zero_cursor (top_decls P) (b_ty b)) (b_ty b) c' ∧
    vt_value t = v.

(** The read-back condition on one store. *)
Definition ReadsAt (P : Top) (b : Boot) (St : Store) (v : RVal) : Prop :=
  ∃ t c', Valid (top_decls P) St t ∧
    vconcl t = VJ (MkPos (b_reg b) []) (zero_cursor (top_decls P) (b_ty b)) (b_ty b) c' ∧ vt_value t = v.

Definition ClaimExec (P : Top) (b : Boot) (evs : Store) (v : RVal) : Prop :=
  ∃ Θ c, program_theta P b = Some Θ ∧ Steps (top_decls P) (top_funs P) (init_cfg P b Θ) c ∧
    cf_expr c = result_expr b ∧ at_boot b (cf_store c) = evs ∧ ReadsAt P b (cf_store c) v.

Definition ClaimExecSteps (P : Top) (b : Boot) (n : nat) (evs : Store) (v : RVal) : Prop :=
  ∃ Θ c, program_theta P b = Some Θ ∧ nsteps (Step (top_decls P) (top_funs P)) n (init_cfg P b Θ) c ∧
    cf_expr c = result_expr b ∧ at_boot b (cf_store c) = evs ∧ ReadsAt P b (cf_store c) v.

Definition ClaimTypeSafety (P : Top) (b : Boot) : Prop :=
  ∃ Θ τ, program_theta P b = Some Θ ∧ TypeSafeAt P b Θ τ.

(** A counted run is a run. *)
Lemma ClaimRunSteps_run P b n evs : ClaimRunSteps P b n evs → ClaimRun P b evs.
Proof. intros (Θ & c & HΘ & Hn & He & Hs). exists Θ, c. split_and!; [done|by eapply rtc_nsteps_2|done|done]. Qed.

(** A counted execution is an execution. *)
Lemma ClaimExecSteps_exec P b n evs v : ClaimExecSteps P b n evs v → ClaimExec P b evs v.
Proof. intros (Θ & c & HΘ & Hn & He & Hs & Hr). exists Θ, c. split_and!; [done|by eapply rtc_nsteps_2|done|done|done]. Qed.

(** An execution gives the run and the read-back; the converse fails, since the
    two may choose different final configurations. *)
Lemma ClaimExec_run_read_back P b evs v : ClaimExec P b evs v → ClaimRun P b evs ∧ ClaimReadBack P b v.
Proof.
  intros (Θ & c & HΘ & Hs & He & Hb & t & c' & Hv & Hc & Hval).
  split; [by exists Θ, c|]. by exists Θ, c, t, c'.
Qed.
