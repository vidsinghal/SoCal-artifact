(** * Step-readiness (def:step-ready)

    A derivation of [Θ; ∅;Σ;C; A;N;U ⊢ e : τ@L_res ⊣ Ω'] is step-ready at
    [Θ] ([StepReady], at its root; [StepReadyAt], of the judgment's own
    components) when:
    - [⊢data] holds, and [Θ ⊢fun fd] for every declaration [fd];
    - [S : WLog(AllocatedPositions(M))];
    - and, read where those hold, clauses swf:complete, swf:constraints and
      swf:nursery of def:storewf hold of [Σ, C, N, M, S] ([Complete],
      [CReal], [Nursery]): exactly these three, not [StoreWF];
    - [Θ] is adequate for the derivation with [S; M; e] exactly as
      wfinv:adequate reads it inside cfgwf:invariant: the invariant's frame
      [judg_frame G Ω None (Some e) S M FD (Some b)], with the subject, the
      selected components, the runtime state, the declarations and the
      bootstrap data, and no result slot. The result's adequacy is a
      separate question ([SoCal.Results.StepReady], [adequate_result_let]).

    **Ambient formation, made explicit.** The source reads [M] as a map of
    its sort (gr:environments-menv): every binding is a layout cursor of its
    position's type, and key atoms are pairwise distinct. Rocq's [MEnv] is a
    bare finite map, so [StepReadyAt] states this as [MWF M]. It is the
    formation a [CfgWF] witness carries ([CfgFormation]). Nothing else is
    added: no admission, groundedness, clause-completeness, or the other
    store clauses.

    The bootstrap data [b] are a parameter: the metatheory fixes them
    (sec:metatheory), and the invariant's adequacy reads them. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Store Syntax Names Envs Resolve Traversal Deriv Chains
  Typing Admission Coherent Alloc StoreWF.

Definition StepReadyAt (DD : Decls) (FD : list FunDecl) (b : Boot) (Θ : Theta) (S : Store) (M : MEnv)
    (G : TyCtx) (Ω : AlCtx) (e : Expr) : Prop :=
  tc_G G = ∅ ∧
  WfDecl DD ∧ (∀ fd, fd ∈ FD → Typing DD FD (JFun (MkFJ Θ fd))) ∧
  WLog (AllocPos DD Θ M) S ∧
  Complete DD Θ S M (tc_S G) ∧ CReal DD Θ S (tc_C G) M ∧ Nursery DD Θ S M (ac_N Ω) ∧
  Adequate DD Θ (judg_frame G Ω None (Some e) S M FD (Some b)) ∧
  MWF DD Θ M.

(** Step-readiness of a derivation, at its root. *)
Definition StepReady (DD : Decls) (FD : list FunDecl) (b : Boot) (Θ : Theta) (S : Store) (M : MEnv)
    (t : rtree TLabel) : Prop :=
  TValid DD FD t ∧
  ∃ G Ω e τ l Ω', tconcl t = JExp (MkEJ Θ G Ω e (MkLTy τ l) Ω') ∧ StepReadyAt DD FD b Θ S M G Ω e.
