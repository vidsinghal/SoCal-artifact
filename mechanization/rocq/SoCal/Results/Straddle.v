(** * Uniqueness of a position-spanning atom at a call output (lem:straddle)

    At a T-App instance with output [L_out^{ρ_out}] and result type [τ], an
    atom [L_x] pending both at [ρ_out] and at [ρ_out.π], for a nonempty
    [π ∈ paths(τ)], in the instance's own input [N], is [L_out].

    - [straddle_core]: the source's argument. swf:straddler, read at
      [ρ_out] with its own entry [E = A(ρ_out)], makes [L_x^{ρ_out}] the
      entry's chain root. T-App's premise [A(ρ_out) = L_out^{ρ_out}] names
      the entry, and its premise [L_out^{ρ_out} ∉ FieldLinks(C)] makes it its
      own chain root ([ChainRoot_self], [ChainRoot_functional]). It reads
      only the straddler clause, the entry observation, the field-link
      exclusion and [ρ_out]'s type ([TyAt]); the result type and the path
      are the spanning witness.
    - [lem_straddle]: the source's statement at an actual T-App instance
      ([Rule_App]), with the source's hypotheses: [⊢data], the write-log
      condition and store well-formedness at the instance's own
      [Σ, C, A, N, U]. The T-App clauses read are [ObsAt … (OLoc L_out)],
      [¬ InFieldLinks C L_out] and [TyAt Θ ρ_out τ]; [⊢data] and the
      write-log condition are carried, not read.
    - [lem_straddle_node]: the same at a valid T-App node of a typing tree.
    - [straddle_by_rule]: a stronger reading. T-App's own premise
      [∀ π_c ∈ paths(τ), π_c ≠ ε → ∀ L_x^{ρ_out.π_c} ∈ N. L_x = L_out]
      already gives the conclusion from the descendant membership alone:
      neither [L_x^{ρ_out} ∈ N] nor any store hypothesis is read. The
      source's proof does not use that premise; both routes are kept. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide
  Envs Results.Envs Names Results.Names Traversal Deriv Results.Deriv Chains Results.Chains
  Typing Results.Typing Store StoreView Alloc Resolve StoreWF.

Section straddle.
  Context {DD : Decls} {FD : list FunDecl}.

  Lemma straddle_pos_eta (ρ : Pos) : ρ = MkPos (pos_region ρ) (pos_path ρ).
  Proof. by destruct ρ. Qed.

  (** The source's argument: swf:straddler at the entry [L_out^{ρ_out}],
      which lies outside the field links. *)
  Theorem straddle_core Θ C A N lout τ π Lx :
    Straddler DD Θ C A N →
    ObsAt DD Θ A (loc_pos lout) (OLoc lout) → ¬ InFieldLinks C lout →
    TyAt DD Θ (loc_pos lout) τ → PathOf DD τ π → π ≠ [] →
    MkLoc Lx (loc_pos lout) ∈ N → MkLoc Lx (pos_extend (loc_pos lout) π) ∈ N →
    Lx = loc_atom lout.
  Proof.
    intros Hstr Hobs Hfl HT Hπ Hne Hx0 Hx.
    assert (Hsp : Spans DD Θ N Lx (MkPos (pos_region (loc_pos lout)) (pos_path (loc_pos lout)))).
    { exists π, τ. rewrite <-straddle_pos_eta. split_and!; [done|done|done|done]. }
    assert (Hroot : ChainRoot C lout (MkLoc Lx (loc_pos lout))).
    { apply (Hstr (pos_region (loc_pos lout)) (pos_path (loc_pos lout)) lout (MkLoc Lx (loc_pos lout)));
        [exact Hobs|exact Hx0|simpl; apply straddle_pos_eta|exact Hsp]. }
    pose proof (ChainRoot_functional C lout _ _ Hroot (ChainRoot_self C lout Hfl)) as Heq.
    by rewrite <-Heq.
  Qed.

  (** lem:straddle at an actual T-App instance, with the source's
      hypotheses. *)
  Theorem lem_straddle Θ S M Γ Σ C A N U ts xs ef f locs args t Ω' Lx π :
    WfDecl DD → WLog (AllocPos DD Θ M) S → StoreWF DD Θ Σ C A N U M S →
    Rule_App DD FD ts xs ef (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EApp f locs args) t Ω') →
    MkLoc Lx (loc_pos (lty_loc t)) ∈ N →
    PathOf DD (lty_ty t) π → π ≠ [] →
    MkLoc Lx (pos_extend (loc_pos (lty_loc t)) π) ∈ N →
    Lx = loc_atom (lty_loc t).
  Proof.
    intros _ _ Hswf Hr Hx0 Hπ Hne Hx. destruct Ω'. simpl in Hr.
    destruct Hr as (_ & _ & _ & _ & _ & _ & _ & HT & _ & Hfl & Hobs & _).
    unfold StoreWF in Hswf. destruct Hswf as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hstr & _).
    exact (straddle_core Θ C A N (lty_loc t) (lty_ty t) π Lx Hstr Hobs Hfl HT Hπ Hne Hx0 Hx).
  Qed.

  (** The same at a valid T-App node. *)
  Corollary lem_straddle_node Θ S M Γ Σ C A N U ts xs ef f locs args t Ω' ks Lx π :
    WfDecl DD → WLog (AllocPos DD Θ M) S → StoreWF DD Θ Σ C A N U M S →
    TValid DD FD (RNode (MkTLabel (RApp ts xs ef)
      (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EApp f locs args) t Ω'))) ks) →
    MkLoc Lx (loc_pos (lty_loc t)) ∈ N →
    PathOf DD (lty_ty t) π → π ≠ [] →
    MkLoc Lx (pos_extend (loc_pos (lty_loc t)) π) ∈ N →
    Lx = loc_atom (lty_loc t).
  Proof.
    intros Hwf Hlog Hswf Hv. apply adequacy_App in Hv as (Hr & _).
    exact (lem_straddle Θ S M Γ Σ C A N U ts xs ef f locs args t Ω' Lx π Hwf Hlog Hswf Hr).
  Qed.

  (** The stronger reading: T-App's own descendant premise. *)
  Theorem straddle_by_rule Θ Γ Σ C A N U ts xs ef f locs args t Ω' Lx π :
    Rule_App DD FD ts xs ef (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EApp f locs args) t Ω') →
    PathOf DD (lty_ty t) π → π ≠ [] →
    MkLoc Lx (pos_extend (loc_pos (lty_loc t)) π) ∈ N →
    Lx = loc_atom (lty_loc t).
  Proof.
    intros Hr Hπ Hne Hx. destruct Ω'. simpl in Hr.
    destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hdesc & _).
    exact (proj2 (proj2 (Hdesc π Hπ Hne)) Lx Hx).
  Qed.
End straddle.
