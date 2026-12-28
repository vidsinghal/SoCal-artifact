(** * A location substitution on constraint and allocation environments

    def:locsubst's actions [Cσ] and [Aσ] at any number of roots, each
    defined only where the source defines it.

    - [Cσ] ([ls_cenv_def]) is defined when [σ]'s action on locations is
      injective on [dom C] ([LSCInj]), whether the two keys it would
      identify are both moved or one moved onto an unmoved one. There it
      rewrites every key and, by [ls_le], every location its value names.
      The bare region of a [start] value is not a location and stays
      ([ls_le]); no region renaming is applied. The underlying map
      ([ls_cenv]) is [SoCal.KeyImage]'s key image, the operation the
      one-root [sl_cenv] already is; outside [LSCInj] it drops colliding
      keys, and [ls_cenv_def] is then [None] rather than that map.
    - [Aσ] ([ls_aenv_def]) is defined at a prefix-separated [σ]
      ([PrefixSep]): two distinct domain regions whose target positions
      stand in one region have target paths neither a prefix of the
      other. Region by region ([ls_aenv]):
      - a domain region has no key, also when it is some domain region's
        target region, its own included;
      - a target region that is no domain region holds a started family
        ([ls_tgt]), whatever it held before;
      - every other region keeps its entry.
      At a path of a target region, the family reads the original [A]
      only, never an environment partly rewritten: beneath a domain
      region [R]'s target prefix it holds [a_R(L)] where [R]'s family
      holds [L] at the residual path, and nothing where [R] has no
      family, an unstarted one, or one undefined there; beneath no target
      prefix it holds what the region's own family holds, if it has one.
      The contributing domain region and residual path ([ls_hit]) are
      found by a search over the domain regions;
      [SoCal.Results.LocSubstEnv] proves that, at a prefix-separated
      [σ], no other region and path contribute.
      Families are read raw (the atom the function holds), not through
      the typed [observe] of def:aenv-core; the two are related in
      [SoCal.Results.LocSubstEnv]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Syntax Envs Subst KeyImage LocAction.

(** ** Constraint environments *)

(** The key image of [C] under [σ]'s location action. *)
Definition ls_cenv (σ : LocSubst) (C : CEnv) : CEnv := kimg (ls_loc σ) (ls_le σ) C.

(** [σ]'s location action is injective on [dom C]. *)
Definition LSCInj (σ : LocSubst) (C : CEnv) : Prop :=
  ∀ k1 k2, k1 ∈ dom C → k2 ∈ dom C → ls_loc σ k1 = ls_loc σ k2 → k1 = k2.

#[global] Instance LSCInj_dec σ C : Decision (LSCInj σ C).
Proof.
  destruct (decide (set_Forall (λ k1, set_Forall (λ k2, ls_loc σ k1 = ls_loc σ k2 → k1 = k2) (dom C)) (dom C)))
    as [H|H]; [left|right]; unfold LSCInj, set_Forall in *; naive_solver.
Defined.

(** [Cσ], defined exactly at [LSCInj]. *)
Definition ls_cenv_def (σ : LocSubst) (C : CEnv) : option CEnv :=
  if decide (LSCInj σ C) then Some (ls_cenv σ C) else None.

(** ** Allocation environments *)

(** [σ]'s domain regions, and the regions its target positions stand in. *)
Definition ls_dregions (σ : LocSubst) : list Region := (ls_roots σ).*2.
Definition ls_tregions (σ : LocSubst) : list Region := omap (λ R, pos_region <$> ls_pos σ R) (ls_dregions σ).

(** Two target positions, neither path a prefix of the other when they
    stand in one region. *)
Definition PosApart (o1 o2 : option Pos) : Prop :=
  match o1, o2 with
  | Some ρ1, Some ρ2 => pos_region ρ1 = pos_region ρ2 → ¬ pos_path ρ1 `prefix_of` pos_path ρ2
  | _, _ => True
  end.

#[global] Instance PosApart_dec o1 o2 : Decision (PosApart o1 o2).
Proof. destruct o1, o2; simpl; apply _. Defined.

(** Prefix separation: distinct domain regions have apart target
    positions. *)
Definition PrefixSep (σ : LocSubst) : Prop :=
  Forall (λ R1, Forall (λ R2, R1 ≠ R2 → PosApart (ls_pos σ R1) (ls_pos σ R2)) (ls_dregions σ)) (ls_dregions σ).

#[global] Instance PrefixSep_dec σ : Decision (PrefixSep σ).
Proof. unfold PrefixSep. apply _. Defined.

(** The residual path of [q] beneath [R]'s target prefix, when that prefix
    stands in [R']. *)
Definition ls_under (σ : LocSubst) (R' : Region) (q : Path) (R : Region) : option Path :=
  match ls_pos σ R with
  | Some ρ => if decide (pos_region ρ = R') then strip_prefix (pos_path ρ) q else None
  | None => None
  end.

(** The domain region and residual path contributing at [R'.q], if any. *)
Definition ls_hit (σ : LocSubst) (R' : Region) (q : Path) : option (Region * Path) :=
  head (omap (λ R, pair R <$> ls_under σ R' q R) (ls_dregions σ)).

(** The family a target region [R'] holds, read from the original [A]. *)
Definition ls_tgt (σ : LocSubst) (A : AEnv) (R' : Region) : Family :=
  λ q, match ls_hit σ R' q with
       | Some (R, q0) => match A !! R with Some (Started f) => ls_atom σ R <$> f q0 | _ => None end
       | None => match A !! R' with Some (Started g) => g q | _ => None end
       end.

(** Every target region started, then every domain region removed: removal
    has priority. *)
Definition ls_aenv (σ : LocSubst) (A : AEnv) : AEnv :=
  foldr delete (foldr (λ R' m, <[R' := Started (ls_tgt σ A R')]> m) A (ls_tregions σ)) (ls_dregions σ).

(** [Aσ], defined exactly at [PrefixSep]. Like [ls_loc], its value has no
    source meaning at a [σ] that is not well formed ([LSWF]). *)
Definition ls_aenv_def (σ : LocSubst) (A : AEnv) : option AEnv :=
  if decide (PrefixSep σ) then Some (ls_aenv σ A) else None.

(** An observation's location rewritten. *)
Definition ls_obs (σ : LocSubst) (o : Obs) : Obs := match o with OPhi => OPhi | OLoc l => OLoc (ls_loc σ l) end.
