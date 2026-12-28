(** * The source-restricted occurrence reading for allocation environments

    The source's families are partial maps from [paths(τ_R)]
    (gr:environments-ap). An atom occurs in a source family exactly where
    the family returns it at one of those paths. The encoding's families
    are arbitrary functions [Path → option Atom], and [AEnvOcc] counts
    every entry, off [paths(τ_R)] too. This is the reading the typing
    rules' own freshness premises use ([FreshCtx]).

    - [SrcAEnvOcc]: the source-restricted reading. A region occurs as a key
      (started, [φ], whatever its state). An atom occurs where a started
      family returns it at a path of the region's type. A missing region
      contributes nothing, and neither does a partial family where it is
      undefined.
    - [AEnvOcc_src]: under [AShape] (every family at a region of [dom Θ],
      entries only at its type's paths) the two readings agree, for every
      name. Without [AShape] they can differ ([ex_off_path] in the
      examples).
    - [lem_rename_atom_src]: for a source-formed input ([AShape] at the
      root), lem:rename-atom's freshness hypothesis read the source's way
      is the encoded one. So no source instance is lost: every source input
      is [AShape], and there the theorem applies with the source's
      hypothesis. This is a correspondence result. For an arbitrary raw
      function the encoded hypothesis is the stronger one, and the theorem
      ([SoCal.Results.RenameAtom.lem_rename_atom]) is stated with it. [AShape]
      is not added to that theorem. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Syntax Names Results.Names Envs Results.Envs Deriv Typing
  Results.Typing Coherent Prepare AtomMap Results.OutputAtoms Results.RenameAtom.

Definition SrcAEnvOcc (DD : Decls) (Θ : Theta) (A : AEnv) (n : Name) : Prop :=
  ∃ R s, A !! R = Some s ∧
    (n = NRegion R ∨ match s with
                     | Started F => ∃ π L, PathsReg DD Θ R π ∧ F π = Some L ∧ n = NAtom L
                     | Unstarted => False
                     end).

(** The six inputs, with the allocation environment read the source's way. *)
Definition SrcStaticOcc (DD : Decls) (Θ : Theta) (G : TyCtx) (Ω : AlCtx) (a : Name) : Prop :=
  a ∈ tenv_names (tc_G G) ∨ a ∈ locset_names (tc_S G) ∨ a ∈ cenv_names (tc_C G) ∨
  SrcAEnvOcc DD Θ (ac_A Ω) a ∨ a ∈ locset_names (ac_N Ω) ∨ a ∈ locset_names (ac_U Ω).

Lemma SrcAEnvOcc_AEnvOcc DD Θ A n : SrcAEnvOcc DD Θ A n → AEnvOcc A n.
Proof.
  intros (R & s & HR & [->|Hs]); exists R, s; split; [done|by left|done|].
  right. destruct s as [|F]; [done|]. destruct Hs as (π & L & _ & HF & ->). by exists π, L.
Qed.

(** Under [AShape], the readings agree; partial families and missing or
    unstarted regions are accounted for by the definitions themselves. *)
Theorem AEnvOcc_src DD Θ A n : AShape DD Θ A → AEnvOcc A n ↔ SrcAEnvOcc DD Θ A n.
Proof.
  intros Hs. split; [|apply SrcAEnvOcc_AEnvOcc].
  intros (R & s & HR & [->|Hn]); exists R, s; split; [done|by left|done|].
  right. destruct s as [|F]; [done|]. destruct Hn as (π & L & HF & ->).
  destruct (Hs R F HR) as (τR & HΘ & Hp). exists π, L. split_and!; [|done|done]. exists τR. split; [done|].
  by apply (Hp π L).
Qed.

Lemma StaticOcc_src DD Θ G Ω n : AShape DD Θ (ac_A Ω) → StaticOcc G Ω n ↔ SrcStaticOcc DD Θ G Ω n.
Proof.
  intros Hs. unfold StaticOcc, SrcStaticOcc. rewrite (AEnvOcc_src DD Θ _ _ Hs). done.
Qed.

(** lem:rename-atom for a source-formed input, with the source's reading
    of the freshness hypothesis. *)
Theorem lem_rename_atom_src DD FD L Lf t Θ G Ω e τ̂ Ω' :
  TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ̂ Ω') →
  AShape DD Θ (ac_A Ω) →
  NAtom Lf ∉ expr_names e → ¬ SrcStaticOcc DD Θ G Ω (NAtom Lf) → NAtom L ∉ expr_binders e →
  TValid DD FD (am_tree (repl L Lf) t) ∧ ClauseComplete (am_tree (repl L Lf) t) ∧
  tconcl (am_tree (repl L Lf) t) =
    JExp (MkEJ Θ (am_tyctx (repl L Lf) G) (am_alctx (repl L Lf) Ω) (atom_rename L Lf e)
            (am_lty (repl L Lf) τ̂) (am_alctx (repl L Lf) Ω')) ∧
  atom_rename L Lf e = am_expr (repl L Lf) e.
Proof.
  intros Hv Hcc Hc Hsh He Hs Hb. apply (lem_rename_atom DD FD L Lf t Θ G Ω e τ̂ Ω'); try done.
  by rewrite (StaticOcc_src DD Θ G Ω _ Hsh).
Qed.
