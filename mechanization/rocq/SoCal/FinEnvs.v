(** * Finite allocation environments: the executable refinement

    The production allocation environment of [SoCal.Envs] holds reference
    families ([Path → option Atom]), which may be partial and infinite. This
    module gives the executable representation: a family is a finite map
    ([gmap Path Atom]), and an environment holds finite states. Each finite
    object denotes a production one ([fam_of_fin], [state_of_fin],
    [aenv_of_fin]); [SoCal.Results.FinEnvs] proves the bridge.

    Nothing here is a second definition of the document's notions: the
    production observation, operations and formation conditions are the
    specification, and every finite operation is proved to refine its
    production counterpart through [aenv_of_fin].
    - The finite observation, insertion, removal and point update are exact
      for arbitrary declarations.
    - The finite constant family and descendant override enumerate paths
      with [paths_of], so they are exact under [WfDecl DD] (D1). Without it
      the production family may be infinite and have no finite
      counterpart. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide Envs.

(** ** Finite families, states and environments *)

(** A finite family. *)
Notation FinFamily := (gmap Path Atom).

(** The production family a finite family denotes. *)
Definition fam_of_fin (F : FinFamily) : Family := λ π, F !! π.

(** The finite family listing a production family on a finite list of
    paths: exact when the family's support lies in the list
    ([fin_of_fam_spec]). *)
Definition fin_of_fam (l : list Path) (f : Family) : FinFamily :=
  list_to_map (omap (λ π, (λ L, (π, L)) <$> f π) l).

Inductive FinAState := FUnstarted | FStarted (F : FinFamily).

Notation FinAEnv := (gmap Region FinAState).

#[global] Instance FinAState_eq_dec : EqDecision FinAState.
Proof. solve_decision. Defined.

Definition state_of_fin (s : FinAState) : AState :=
  match s with FUnstarted => Unstarted | FStarted F => Started (fam_of_fin F) end.

(** The production environment a finite one denotes: the same regions, each
    with the denoted state. *)
Definition aenv_of_fin (A : FinAEnv) : AEnv := state_of_fin <$> A.

(** The [⊢data]-relative relations the finite constructions are checked
    against. [ConstFam τ L F]: [F] is [L_const] on [paths(τ)].
    [DescOverride τR π L F F']: [F'] is [F] overridden by [L] on
    [Desc(R, π)]. *)
Definition ConstFam (DD : Decls) (τ : Ty) (L : Atom) (F : FinFamily) : Prop :=
  ∀ π L', F !! π = Some L' ↔ L' = L ∧ PathOf DD τ π.

Definition DescOverride (DD : Decls) (τR : Ty) (π : Path) (L : Atom) (F F' : FinFamily) : Prop :=
  (∀ π', Desc DD τR π π' → F' !! π' = Some L) ∧ (∀ π', ¬ Desc DD τR π π' → F' !! π' = F !! π').

Section fin.
  Context (DD : Decls) (Θ : Theta).

  (** [L_const] on [paths(τ)], enumerated. *)
  Definition fin_const (τ : Ty) (L : Atom) : FinFamily :=
    list_to_map ((λ π, (π, L)) <$> paths_of DD τ).

  (** [F] overridden by [L] on [π · paths(τ)], with [τ = typeAt(τ_R, π)]. *)
  Definition fin_desc_fam (τ : Ty) (π : Path) (L : Atom) (F : FinFamily) : FinFamily :=
    foldr (λ πc F, <[π ++ πc := L]> F) F (paths_of DD τ).

  (** [A(R.π)] on a finite environment: [observe] read through lookups. *)
  Definition fin_observe (A : FinAEnv) (R : Region) (π : Path) : option Obs :=
    τR ← Θ !! R;
    if decide (PathOf DD τR π) then
      match A !! R with
      | Some FUnstarted => Some OPhi
      | Some (FStarted F) => (λ L, OLoc (MkLoc L (MkPos R π))) <$> F !! π
      | None => None
      end
    else None.

  Definition fin_insert (A : FinAEnv) (R : Region) : option FinAEnv :=
    match A !! R with None => Some (<[R := FUnstarted]> A) | Some _ => None end.

  Definition fin_remove (A : FinAEnv) (R : Region) : FinAEnv := delete R A.

  Definition fin_start (A : FinAEnv) (R : Region) (L : Atom) : option FinAEnv :=
    (λ τR, <[R := FStarted (fin_const τR L)]> A) <$> Θ !! R.

  Definition fin_point (A : FinAEnv) (R : Region) (π : Path) (L : Atom) : option FinAEnv :=
    τR ← Θ !! R;
    if decide (PathOf DD τR π) then
      match A !! R with
      | Some (FStarted F) => Some (<[R := FStarted (<[π := L]> F)]> A)
      | _ => None
      end
    else None.

  Definition fin_desc (A : FinAEnv) (R : Region) (π : Path) (L : Atom) : option FinAEnv :=
    τR ← Θ !! R;
    τ ← type_at_exact DD τR π;
    match A !! R with
    | Some (FStarted F) => Some (<[R := FStarted (fin_desc_fam τ π L F)]> A)
    | _ => None
    end.
End fin.
