/-
L03 (legal source program): build `S Z`, then `case` on it; the adequacy
witness's Program 2.

Purpose. A thin wrapper around `SoCal.Witness.P2` (generated into
`SoCal.Examples.Programs.Witness`, imported by Adequacy/Witness.lean),
whose proofs are reused, not duplicated. Beyond L02 it exercises T-Case and
T-Pattern (a clause binder at a fresh atom, `z : Nat@L3^R` at the self field)
and D-Case, which reads the tag `S` at `R.ε[0]`, traverses nothing factored,
and binds the clause binder to a fresh atom `F2^R` at the cursor `⟨1⟩` (the
`Z`). It adds what the witness lacks: the final store's events and location
map, and a traversal from the zero cursor reading `S(Z)` back.

Listing: generated on its page from `mechanization/examples/programs/L03.program.json` (atoms `L` =
`aL`, `L1` = `aL1`, `L3` = `aL3`; region `R` = `rR`; variables `x` = `vx`, `y` = `vy`, `z` = `vz`).
The program data `pats2`, `body2B`, `main2`, `P2` (with L02's `decls` and `b1`) are generated from
that file into the shared module `SoCal.Examples.Programs.Witness` (namespace `SoCal.Witness`).

Classification: legal source program. Proved: `Admitted P2 b1`; the six-step
run (the last a D-Case) to `locval(L^R)`; final store `[(R.ε[1], Z), (R.ε[0], S)]`
and final location map `{L^R ↦ ⟨0⟩, F1^R ↦ ⟨1⟩, F2^R ↦ ⟨1⟩}`; a traversal of
`Nat` from the zero cursor reading exactly those two cells; `thm_type_safety`
at the initial and final configurations.
-/
import SoCal.Examples.Common
import SoCal.Examples.ClaimShapes
import SoCal.Adequacy.Witness

namespace SoCal.Examples.Legal.L03

open SoCal SoCal.Examples SoCal.Witness

abbrev P : Program := Witness.P2
abbrev b : Boot := Witness.b1

theorem hcons : ConsistentAnnotations Witness.P2 Witness.b1 := Witness.hcons2
theorem hdecl : DeclaredAnnotations Witness.P2 Witness.b1 := Witness.hdecl2
theorem hsb : SinglyBound Witness.P2.main Witness.P2.funs Witness.b1.L Witness.b1.R := Witness.hsb2

theorem typable : Typable Witness.P2 Witness.b1 := by
  obtain ⟨A', N', U', h⟩ := Witness.hprog2
  exact ⟨A', N', U', _, h⟩

theorem admitted : Admitted Witness.P2 Witness.b1 := ⟨hcons, hdecl, hsb, typable⟩

/-- The witness's run counted: the 6 steps `Witness.run2_step1`–`run2_step6`, from the initial configuration
`⟨Θ_{P;b}; ε; {L^R ↦ c₀}; e⟩`. -/
theorem run_steps : SoCal.Exec.NSteps Witness.P2.decls Witness.P2.funs 6 (programTheta Witness.P2 Witness.b1) []
    (initM Witness.b1 Witness.c0) Witness.P2.main
    (programTheta Witness.P2 Witness.b1) Witness.S3b Witness.MFin2 Witness.eFin :=
  .succ Witness.run2_step1 <| .succ Witness.run2_step2 <| .succ Witness.run2_step3 <|
    .succ Witness.run2_step4 <| .succ Witness.run2_step5 <| .succ Witness.run2_step6 <| .zero _ _ _ _

/-- The run of `Witness.run2`, from the initial configuration: derived from `run_steps`. -/
theorem run : MultiStep Witness.P2.decls Witness.P2.funs (programTheta Witness.P2 Witness.b1) []
    (initM Witness.b1 Witness.c0) Witness.P2.main
    (programTheta Witness.P2 Witness.b1) Witness.S3b Witness.MFin2 Witness.eFin := run_steps.multi

/-- The final store: `Z` written at `R.ε[1]`, then `S` at `R.ε[0]`. -/
theorem final_store : Witness.S3b = [(⟨⟨rR, []⟩, 1⟩, kZ), (⟨⟨rR, []⟩, 0⟩, kS)] := rfl

/-- The final location map: the bootstrap `L^R ↦ ⟨0⟩`, the `advanceTags`
atom `F1^R ↦ ⟨1⟩` (renamed from `L1`), and the case binder's atom
`F2^R ↦ ⟨1⟩` (renamed from `L3`), both at the `Z`. -/
theorem final_menv : Witness.MFin2 =
    Function.update (Function.update (initM Witness.b1 Witness.c0) ⟨aF1, ⟨rR, []⟩⟩
      (some (.mk 1 fun _ => none))) ⟨aF2, ⟨rR, []⟩⟩ (some (.mk 1 fun _ => none)) := rfl

theorem isCursor0 : IsCursor decls tNat Witness.c0 :=
  .mk _ _ _ (fun _ => tNat) (fun κ => by simpa using not_inFac κ) (by simp) (by simp)

/-- The traversal of `Nat` from the zero cursor at `R.ε` over the final store. -/
noncomputable def vwfResult : VWF decls Witness.S3b ρ0 Witness.c0 tNat (.mk 2 fun _ => none) :=
  VWF.data ρ0 0 (fun _ => none) tNat kS [tNat] 0 1 (fun _ => Witness.c0)
    (fun j => j.elim0) (fun j => j.elim0) (fun k => .mk (k.1 + 1) fun _ => none) isCursor0
    ⟨1, rfl⟩ inC_S nf_S.symm rfl rfl (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) rfl
    (fun k => match k with | ⟨0, _⟩ => vwfZ Witness.S3b ⟨0, rfl⟩)

theorem result_reads :
    Nonempty (VWF decls Witness.S3b ρ0 Witness.c0 tNat (.mk 2 fun _ => none)) := ⟨vwfResult⟩

/-- The traversal reads exactly `R.ε[0]` and `R.ε[1]`, which hold `S` and `Z`. -/
theorem result_tags :
    vwfResult.reads = {⟨ρ0, 0⟩, ⟨ρ0, 1⟩} ∧ Holds Witness.S3b ρ0 0 kS ∧ Holds Witness.S3b ρ0 1 kZ := by
  refine ⟨?_, ⟨1, rfl⟩, ⟨0, rfl⟩⟩
  ext a
  simp [vwfResult, vwfZ, VWF.reads, Set.mem_iUnion, Fin.exists_fin_one]

theorem safe_initial :
    CfgWF Witness.P2.decls Witness.P2.funs (programTheta Witness.P2 Witness.b1) Witness.b1 []
      (initM Witness.b1 Witness.c0) Witness.P2.main tNat := by
  obtain ⟨A', N', U', ⟨Dp⟩⟩ := Witness.hprog2
  exact (thm_type_safety hcons hdecl hsb Dp Witness.hzero2 (.refl _ _ _ _)).2.1

theorem safe_final : Theta.Ext (programTheta Witness.P2 Witness.b1) (programTheta Witness.P2 Witness.b1) ∧
    CfgWF Witness.P2.decls Witness.P2.funs (programTheta Witness.P2 Witness.b1) Witness.b1
      Witness.S3b Witness.MFin2 Witness.eFin tNat ∧ Witness.eFin.IsVal := by
  obtain ⟨A', N', U', ⟨Dp⟩⟩ := Witness.hprog2
  have h := thm_type_safety hcons hdecl hsb Dp Witness.hzero2 run
  exact ⟨h.1, h.2.1, trivial⟩

/-! ### The catalog's claims

Each theorem below states one claim of `mechanization/examples/programs/L03.claims.json` in the
shape `SoCal.Examples.Claim` gives its kind; `SoCal.Examples.Programs.Claims` (generated) checks it
against the claims file. Admission is `admitted` itself. -/

section claims

open SoCal.Exec

/-- Claim `L03.execution`: the run `run_steps` reaches `locval(L^R)` in exactly 6 steps; its final
store (`final_store`) has these two events, all at `R`, writes no address twice, and reads `S(Z)`
(`vwfResult`): one final configuration. -/
theorem claim_execution : Claim.ExecStepsStore Witness.P2 Witness.b1 6 2
    [(⟨⟨rR, []⟩, 1⟩, kZ), (⟨⟨rR, []⟩, 0⟩, kS)]
    (.node kS [.node kZ []]) :=
  ⟨Witness.c0, Witness.hzero2, _, _, _, run_steps, rfl, rfl, by decide, _, vwfResult, rfl⟩

/-- Claim `L03.type-safety`: `thm_type_safety` from the initial configuration (`safe_initial` and
`safe_final` are its instances at the first and last configurations of `run`). -/
theorem claim_type_safety : Claim.TypeSafety Witness.P2 Witness.b1 :=
  Claim.TypeSafety.of_admitted admitted Witness.hzero2

end claims

end SoCal.Examples.Legal.L03
