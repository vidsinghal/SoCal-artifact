/-
L02 (legal source program): build `S Z`, the adequacy witness's Program 1.

Purpose. A thin wrapper around `SoCal.Witness.P1` (generated into
`SoCal.Examples.Programs.Witness`, imported by Adequacy/Witness.lean),
whose proofs are reused, not duplicated. It exercises T-LetLoc-Advance-Tags
(the self field of `S` is reached by `advanceTags`), T-Let, T-DataConstructor
at `p = 0` and at `p = 1`, and the four-step run D-LetLoc-Advance-Tags,
D-DataConstructor, D-Let-Val, D-DataConstructor. It adds what the witness
lacks: the final store's events and a traversal from the zero cursor that
reads `S(Z)` back.

Listing: generated on its page from `mechanization/examples/programs/L02.program.json` (atoms `L` =
`aL`, `L1` = `aL1`; region `R` = `rR`; variable `x` = `vx`). The program data `decls`, `body1`,
`main1`, `P1`, `b1` are generated from that file into the shared module
`SoCal.Examples.Programs.Witness` (namespace `SoCal.Witness`).

Classification: legal source program. Proved: `Admitted P1 b1`; a four-step
run to `locval(L^R)`; final store `[(R.ε[1], Z), (R.ε[0], S)]`
(`Z` written first, at `R.ε[1]`, then `S` at `R.ε[0]`); a traversal of `Nat` from the zero cursor at
`R.ε` reading exactly those two cells; `thm_type_safety` at the initial and
final configurations.
-/
import SoCal.Examples.Common
import SoCal.Examples.ClaimShapes
import SoCal.Adequacy.Witness

namespace SoCal.Examples.Legal.L02

open SoCal SoCal.Examples SoCal.Witness

abbrev P : Program := Witness.P1
abbrev b : Boot := Witness.b1

theorem hcons : ConsistentAnnotations Witness.P1 Witness.b1 := Witness.hcons
theorem hdecl : DeclaredAnnotations Witness.P1 Witness.b1 := Witness.hdecl
theorem hsb : SinglyBound Witness.P1.main Witness.P1.funs Witness.b1.L Witness.b1.R := Witness.hsb

theorem typable : Typable Witness.P1 Witness.b1 := by
  obtain ⟨A', N', U', h⟩ := Witness.hprog
  exact ⟨A', N', U', _, h⟩

theorem admitted : Admitted Witness.P1 Witness.b1 := ⟨hcons, hdecl, hsb, typable⟩

/-- The witness's run counted: the 4 steps `Witness.step1`–`step4`, from the initial configuration
`⟨Θ_{P;b}; ε; {L^R ↦ c₀}; e⟩`. -/
theorem run_steps : SoCal.Exec.NSteps Witness.P1.decls Witness.P1.funs 4 (programTheta Witness.P1 Witness.b1) []
    (initM Witness.b1 Witness.c0) Witness.P1.main
    (programTheta Witness.P1 Witness.b1) Witness.SFin Witness.M1 Witness.eFin :=
  .succ Witness.step1 <| .succ Witness.step2 <| .succ Witness.step3 <|
    .succ Witness.step4 <| .zero _ _ _ _

/-- The run of `Witness.run`, from the initial configuration: derived from `run_steps`. -/
theorem run : MultiStep Witness.P1.decls Witness.P1.funs (programTheta Witness.P1 Witness.b1) []
    (initM Witness.b1 Witness.c0) Witness.P1.main
    (programTheta Witness.P1 Witness.b1) Witness.SFin Witness.M1 Witness.eFin := run_steps.multi

/-- The final store: `Z` written at `R.ε[1]`, then `S` at `R.ε[0]`. -/
theorem final_store :
    Witness.SFin = [(⟨⟨rR, []⟩, 1⟩, kZ), (⟨⟨rR, []⟩, 0⟩, kS)] := rfl

theorem isCursor0 : IsCursor decls tNat Witness.c0 :=
  .mk _ _ _ (fun _ => tNat) (fun κ => by simpa using not_inFac κ) (by simp) (by simp)

/-- The traversal of `Nat` from the zero cursor at `R.ε` over the final store:
`S` at `R.ε[0]`, whose one self field is the `Z` at `R.ε[1]`; it ends at `⟨2⟩`. -/
noncomputable def vwfResult : VWF decls Witness.SFin ρ0 Witness.c0 tNat (.mk 2 fun _ => none) :=
  VWF.data ρ0 0 (fun _ => none) tNat kS [tNat] 0 1 (fun _ => Witness.c0)
    (fun j => j.elim0) (fun j => j.elim0) (fun k => .mk (k.1 + 1) fun _ => none) isCursor0
    ⟨1, rfl⟩ inC_S nf_S.symm rfl rfl (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) rfl
    (fun k => match k with | ⟨0, _⟩ => vwfZ Witness.SFin ⟨0, rfl⟩)

theorem result_reads :
    Nonempty (VWF decls Witness.SFin ρ0 Witness.c0 tNat (.mk 2 fun _ => none)) := ⟨vwfResult⟩

/-- The traversal reads exactly `R.ε[0]` and `R.ε[1]`, which hold `S` and `Z`:
the value at `L^R` is `S(Z)`. -/
theorem result_tags :
    vwfResult.reads = {⟨ρ0, 0⟩, ⟨ρ0, 1⟩} ∧ Holds Witness.SFin ρ0 0 kS ∧ Holds Witness.SFin ρ0 1 kZ := by
  refine ⟨?_, ⟨1, rfl⟩, ⟨0, rfl⟩⟩
  ext a
  simp [vwfResult, vwfZ, VWF.reads, Set.mem_iUnion, Fin.exists_fin_one]

theorem safe_initial :
    CfgWF Witness.P1.decls Witness.P1.funs (programTheta Witness.P1 Witness.b1) Witness.b1 []
      (initM Witness.b1 Witness.c0) Witness.P1.main tNat := Witness.safety_initial.2.1

theorem safe_final : Theta.Ext (programTheta Witness.P1 Witness.b1) (programTheta Witness.P1 Witness.b1) ∧
    CfgWF Witness.P1.decls Witness.P1.funs (programTheta Witness.P1 Witness.b1) Witness.b1
      Witness.SFin Witness.M1 Witness.eFin tNat ∧ Witness.eFin.IsVal :=
  ⟨Witness.safety_final.1, Witness.safety_final.2.1, trivial⟩

/-! ### The catalog's claims

Each theorem below states one claim of `mechanization/examples/programs/L02.claims.json` in the
shape `SoCal.Examples.Claim` gives its kind; `SoCal.Examples.Programs.Claims` (generated) checks it
against the claims file. Admission is `admitted` itself. -/

section claims

open SoCal.Exec

/-- Claim `L02.execution`: the run `run_steps` reaches `locval(L^R)` in exactly 4 steps; its final
store (`final_store`) has these two events, all at `R`, writes no address twice, and reads `S(Z)`
(`vwfResult`): one final configuration. -/
theorem claim_execution : Claim.ExecStepsStore Witness.P1 Witness.b1 4 2
    [(⟨⟨rR, []⟩, 1⟩, kZ), (⟨⟨rR, []⟩, 0⟩, kS)]
    (.node kS [.node kZ []]) :=
  ⟨Witness.c0, Witness.hzero, _, _, _, run_steps, rfl, rfl, by decide, _, vwfResult, rfl⟩

/-- Claim `L02.type-safety`: `thm_type_safety` from the initial configuration (`safe_initial` and
`safe_final` are its instances at the first and last configurations of `run`). -/
theorem claim_type_safety : Claim.TypeSafety Witness.P1 Witness.b1 :=
  Claim.TypeSafety.of_admitted admitted Witness.hzero

end claims

end SoCal.Examples.Legal.L02
