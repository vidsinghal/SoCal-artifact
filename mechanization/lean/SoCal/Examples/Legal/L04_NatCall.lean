/-
L04 (legal source program): build `S Z` with the `Z` written by a function
call; the adequacy witness's Program 3.

Purpose. A thin wrapper around `SoCal.Witness.P3` (generated into
`SoCal.Examples.Programs.Witness`, imported by Adequacy/Witness.lean),
whose proofs are reused, not duplicated. Beyond L02 it exercises
T-FunctionDef (a zero-argument function quantifying one location `M^R2` in its
own region `R2`), T-App, the program region typing environment gaining the
scheme's result region `R2 ↦ Nat`, and D-App, which substitutes the call's
location `F1^R` for `M^R2` in the body. It adds what the witness lacks: the
final store's events and a traversal from the zero cursor reading `S(Z)` back.

Listing: generated on its page from `mechanization/examples/programs/L04.program.json` (atoms `L` =
`aL`, `L1` = `aL1`, `M` = `aM`; regions `R` = `rR`, `R2` = `rR2`; variables `x` = `vx`, `f` = `vf`
(`mkZ` in earlier listings)). The program data `schemeZ`, `fdZ`, `body3`, `main3`, `P3` (with L02's
`decls` and `b1`) are generated from that file into the shared module
`SoCal.Examples.Programs.Witness` (namespace `SoCal.Witness`).

Classification: legal source program. Proved: `Admitted P3 b1`; the five-step
run (one step a D-App) to `locval(L^R)`; final store `[(R.ε[1], Z), (R.ε[0], S)]`
(the call's write lands in `R`, not `R2`); a traversal of `Nat` from the zero
cursor reading exactly those two cells; `thm_type_safety` at the initial and
final configurations.
-/
import SoCal.Examples.Common
import SoCal.Examples.ClaimShapes
import SoCal.Adequacy.Witness

namespace SoCal.Examples.Legal.L04

open SoCal SoCal.Examples SoCal.Witness

abbrev P : Program := Witness.P3
abbrev b : Boot := Witness.b1

theorem hcons : ConsistentAnnotations Witness.P3 Witness.b1 := Witness.hcons3
theorem hdecl : DeclaredAnnotations Witness.P3 Witness.b1 := Witness.hdecl3
theorem hsb : SinglyBound Witness.P3.main Witness.P3.funs Witness.b1.L Witness.b1.R := Witness.hsb3

theorem typable : Typable Witness.P3 Witness.b1 := by
  obtain ⟨A', N', U', h⟩ := Witness.hprog3
  exact ⟨A', N', U', _, h⟩

theorem admitted : Admitted Witness.P3 Witness.b1 := ⟨hcons, hdecl, hsb, typable⟩

/-- `Θ_{P3;b1}` is `{R ↦ Nat, R2 ↦ Nat}`: the bootstrap pair and `f`'s
result region. -/
theorem theta_iff {R : Region} {τ : Ty} :
    programTheta Witness.P3 Witness.b1 R = some τ ↔ (R = rR2 ∨ R = rR) ∧ τ = tNat :=
  Witness.theta3_iff

/-- The witness's run counted: the 5 steps `Witness.run3_step1`–`run3_step5`, from the initial configuration
`⟨Θ_{P;b}; ε; {L^R ↦ c₀}; e⟩`. -/
theorem run_steps : SoCal.Exec.NSteps Witness.P3.decls Witness.P3.funs 5 (programTheta Witness.P3 Witness.b1) []
    (initM Witness.b1 Witness.c0) Witness.P3.main
    (programTheta Witness.P3 Witness.b1) Witness.S3b Witness.M1b Witness.eFin :=
  .succ Witness.run3_step1 <| .succ Witness.run3_step2 <| .succ Witness.run3_step3 <|
    .succ Witness.run3_step4 <| .succ Witness.run3_step5 <| .zero _ _ _ _

/-- The run of `Witness.run3`, from the initial configuration: derived from `run_steps`. -/
theorem run : MultiStep Witness.P3.decls Witness.P3.funs (programTheta Witness.P3 Witness.b1) []
    (initM Witness.b1 Witness.c0) Witness.P3.main
    (programTheta Witness.P3 Witness.b1) Witness.S3b Witness.M1b Witness.eFin := run_steps.multi

/-- The final store: `Z` written (by `f`'s body, at `F1^R`) at `R.ε[1]`,
then `S` at `R.ε[0]`. Nothing is written in `R2`. -/
theorem final_store : Witness.S3b = [(⟨⟨rR, []⟩, 1⟩, kZ), (⟨⟨rR, []⟩, 0⟩, kS)] := rfl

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
    CfgWF Witness.P3.decls Witness.P3.funs (programTheta Witness.P3 Witness.b1) Witness.b1 []
      (initM Witness.b1 Witness.c0) Witness.P3.main tNat := by
  obtain ⟨A', N', U', ⟨Dp⟩⟩ := Witness.hprog3
  exact (thm_type_safety hcons hdecl hsb Dp Witness.hzero3 (.refl _ _ _ _)).2.1

theorem safe_final : Theta.Ext (programTheta Witness.P3 Witness.b1) (programTheta Witness.P3 Witness.b1) ∧
    CfgWF Witness.P3.decls Witness.P3.funs (programTheta Witness.P3 Witness.b1) Witness.b1
      Witness.S3b Witness.M1b Witness.eFin tNat ∧ Witness.eFin.IsVal := by
  obtain ⟨A', N', U', ⟨Dp⟩⟩ := Witness.hprog3
  have h := thm_type_safety hcons hdecl hsb Dp Witness.hzero3 run
  exact ⟨h.1, h.2.1, trivial⟩

/-! ### The catalog's claims

Each theorem below states one claim of `mechanization/examples/programs/L04.claims.json` in the
shape `SoCal.Examples.Claim` gives its kind; `SoCal.Examples.Programs.Claims` (generated) checks it
against the claims file. Admission is `admitted` itself. -/

section claims

open SoCal.Exec

/-- Claim `L04.execution`: the run `run_steps` reaches `locval(L^R)` in exactly 5 steps; its final
store (`final_store`) has these two events, all at `R`, writes no address twice, and reads `S(Z)`
(`vwfResult`): one final configuration. -/
theorem claim_execution : Claim.ExecStepsStore Witness.P3 Witness.b1 5 2
    [(⟨⟨rR, []⟩, 1⟩, kZ), (⟨⟨rR, []⟩, 0⟩, kS)]
    (.node kS [.node kZ []]) :=
  ⟨Witness.c0, Witness.hzero3, _, _, _, run_steps, rfl, rfl, by decide, _, vwfResult, rfl⟩

/-- Claim `L04.type-safety`: `thm_type_safety` from the initial configuration (`safe_initial` and
`safe_final` are its instances at the first and last configurations of `run`). -/
theorem claim_type_safety : Claim.TypeSafety Witness.P3 Witness.b1 :=
  Claim.TypeSafety.of_admitted admitted Witness.hzero3

end claims

end SoCal.Examples.Legal.L04
