(** * lem:type-safety-general and thm:type-safety

    lem:type-safety-general (Lean [lem_type_safety_general],
    [Results/TypeSafety.lean]) and thm:type-safety (Lean [thm_type_safety],
    [type_safety_of_admitted], [Results/InitialCfg.lean]).

    - [lem_type_safety_general]: from an initial [CfgWF] at [τ] and an
      actual [Steps] sequence (the production [rtc Step]), the reached
      configuration extends the initial [Θ], is well formed at the same
      [τ], and its expression is a value or it takes an actual [Step] whose
      [Θ] extends the current one. Its first two conclusions are
      [lem_preservation_compose]; the third is [thm_progress] at the reached
      configuration, whose well-formedness the first part has derived. No
      intermediate or final well-formedness, next step, termination,
      determinism or frontier oracle is assumed. [lem_type_safety_general_loc]
      reads the value as a location value ([thm_progress_loc]).
    - [thm_type_safety_at]: the same from a program's own initial
      configuration [init_cfg P b Θ = ⟨Θ_{P;b}; ε; M_0; e_0⟩], its
      well-formedness derived by [lem_initial_cfgwf] from the admission witness
      [AdmittedWith P b Θ t τ̂ Ω'], never assumed.
    - [thm_type_safety]: thm:type-safety with its hypotheses unbundled as
      the source lists them: consistent region annotations ([Consistent]),
      declared annotations ([DeclaredAnn]), global binder uniqueness and
      scope discipline against the bootstrap ([SinglyBound]), [Θ] the
      program's region typing environment ([program_theta P b = Some Θ]),
      and a T-Program derivation of [Θ ⊢prog P : τ@l_res ⊣ Ω'] at [b]'s
      bootstrap region and atom ([ProgDeriv]; its main-expression premise
      stands at the same located type by T-Program's premise list). [M_0]
      is [init_menv] (the zero cursor of [τ_b], computed; [⊢data] is a
      T-Program premise), and [S_0 = ε].
    - [type_safety_of_admitted]: the admission-level form, at
      [IsAdmitted P b].

    The result datatype [τ] is the same at every reached configuration.
    The result location is not: [CfgWF] reads it existentially, and a step
    may rename it ([thm_preservation_witnesses]: [l'' = ρ(l)]), so nothing
    here states where the result is along a run.

    These theorems are about [Step] ([SoCal.Dynamic]), the encoding of the
    document's dynamic rules; CORRESPONDENCE-HISTORY.md#milestone-91
    records, rule by rule, why it is the document's relation (readings
    753–761; summary in CORRESPONDENCE.md, Representation at a glance). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Store Syntax Names Envs Results.Envs Deriv Typing
  Admission Results.Admission Dynamic StoreWF Results.StoreWF Results.Progress Results.InitCfg
  Results.CfgPreservation.

(** ** lem:type-safety-general *)

Section general.
  Context {DD : Decls} {FD : list FunDecl} {b : Boot}.

  Theorem lem_type_safety_general Θ0 S0 M0 e0 τ Θk Sk Mk ek :
    CfgWF DD FD b Θ0 S0 M0 e0 τ → Steps DD FD (MkCfg Θ0 S0 M0 e0) (MkCfg Θk Sk Mk ek) →
    ThetaExt Θ0 Θk ∧ CfgWF DD FD b Θk Sk Mk ek τ ∧
    ((∃ v, ek = EVal v) ∨
     ∃ Θk1 Sk1 Mk1 ek1, ThetaExt Θk Θk1 ∧ Step DD FD (MkCfg Θk Sk Mk ek) (MkCfg Θk1 Sk1 Mk1 ek1)).
  Proof.
    intros H Hs. destruct (lem_preservation_compose _ _ _ _ _ _ _ _ _ H Hs) as [Hext Hk].
    split_and!; [exact Hext|exact Hk|].
    destruct (thm_progress ek τ Hk) as [Hv|(Θ'' & S'' & M'' & e'' & Hsub & Hst)]; [by left|].
    right. exists Θ'', S'', M'', e''. split; [by apply ThetaExt_iff_subseteq|exact Hst].
  Qed.

  (** At a well-formed configuration a value is a location value. *)
  Corollary lem_type_safety_general_loc Θ0 S0 M0 e0 τ Θk Sk Mk ek :
    CfgWF DD FD b Θ0 S0 M0 e0 τ → Steps DD FD (MkCfg Θ0 S0 M0 e0) (MkCfg Θk Sk Mk ek) →
    ThetaExt Θ0 Θk ∧ CfgWF DD FD b Θk Sk Mk ek τ ∧
    ((∃ l, ek = EVal (VLoc l)) ∨
     ∃ Θk1 Sk1 Mk1 ek1, ThetaExt Θk Θk1 ∧ Step DD FD (MkCfg Θk Sk Mk ek) (MkCfg Θk1 Sk1 Mk1 ek1)).
  Proof.
    intros H Hs. destruct (lem_preservation_compose _ _ _ _ _ _ _ _ _ H Hs) as [Hext Hk].
    split_and!; [exact Hext|exact Hk|].
    destruct (thm_progress_loc ek τ Hk) as [Hv|(Θ'' & S'' & M'' & e'' & Hsub & Hst)]; [by left|].
    right. exists Θ'', S'', M'', e''. split; [by apply ThetaExt_iff_subseteq|exact Hst].
  Qed.
End general.

(** ** thm:type-safety *)

Section program.
  Context (P : Top) (b : Boot).

  Local Notation DD := (top_decls P).
  Local Notation FD := (top_funs P).

  (** From the admission witness: the initial configuration's
      well-formedness is [lem_initial_cfgwf]'s, at [τ̂]'s type. *)
  Theorem thm_type_safety_at Θ t τ̂ Ω' Θk Sk Mk ek :
    AdmittedWith P b Θ t τ̂ Ω' →
    Steps DD FD (init_cfg P b Θ) (MkCfg Θk Sk Mk ek) →
    ThetaExt Θ Θk ∧ CfgWF DD FD b Θk Sk Mk ek (lty_ty τ̂) ∧
    ((∃ v, ek = EVal v) ∨
     ∃ Θk1 Sk1 Mk1 ek1, ThetaExt Θk Θk1 ∧ Step DD FD (MkCfg Θk Sk Mk ek) (MkCfg Θk1 Sk1 Mk1 ek1)).
  Proof.
    intros Ha Hs. exact (lem_type_safety_general _ _ _ _ _ _ _ _ _ (lem_initial_cfgwf P b Θ t τ̂ Ω' Ha) Hs).
  Qed.

  (** thm:type-safety, its hypotheses as the source lists them; the
      program judgment's result is [τ@l_res], and the conclusion reads [τ]
      only. *)
  Theorem thm_type_safety Θ t τ lres Ω' Θk Sk Mk ek :
    Consistent P b → DeclaredAnn P b → SinglyBound P b → program_theta P b = Some Θ →
    ProgDeriv P b Θ t (MkLTy τ lres) Ω' →
    Steps DD FD (MkCfg Θ [] (init_menv DD b) (top_main P)) (MkCfg Θk Sk Mk ek) →
    ThetaExt Θ Θk ∧ CfgWF DD FD b Θk Sk Mk ek τ ∧
    ((∃ v, ek = EVal v) ∨
     ∃ Θk1 Sk1 Mk1 ek1, ThetaExt Θk Θk1 ∧ Step DD FD (MkCfg Θk Sk Mk ek) (MkCfg Θk1 Sk1 Mk1 ek1)).
  Proof.
    intros Hc Hd Hsb HΘ Hp Hs.
    exact (thm_type_safety_at Θ t (MkLTy τ lres) Ω' Θk Sk Mk ek (conj Hc (conj Hd (conj Hsb (conj HΘ Hp)))) Hs).
  Qed.

  (** At an admitted program: [Θ_{P;b}] exists, the program has its
      judgment at it, the initial configuration is well formed at the
      result type, and every configuration a run reaches is safe. *)
  Corollary type_safety_of_admitted :
    IsAdmitted P b →
    ∃ Θ τ̂ Ω', program_theta P b = Some Θ ∧ Typing DD FD (JProg (MkPrJ Θ P τ̂ Ω')) ∧
      CfgWF DD FD b Θ [] (init_menv DD b) (top_main P) (lty_ty τ̂) ∧
      ∀ Θk Sk Mk ek, Steps DD FD (init_cfg P b Θ) (MkCfg Θk Sk Mk ek) →
        ThetaExt Θ Θk ∧ CfgWF DD FD b Θk Sk Mk ek (lty_ty τ̂) ∧
        ((∃ v, ek = EVal v) ∨
         ∃ Θk1 Sk1 Mk1 ek1, ThetaExt Θk Θk1 ∧ Step DD FD (MkCfg Θk Sk Mk ek) (MkCfg Θk1 Sk1 Mk1 ek1)).
  Proof.
    intros (Θ & t & τ̂ & Ω' & Ha). exists Θ, τ̂, Ω'. split_and!.
    - by destruct Ha as (_ & _ & _ & ? & _).
    - by eapply admitted_typing.
    - by eapply lem_initial_cfgwf.
    - intros Θk Sk Mk ek Hs. exact (thm_type_safety_at Θ t τ̂ Ω' Θk Sk Mk ek Ha Hs).
  Qed.
End program.
