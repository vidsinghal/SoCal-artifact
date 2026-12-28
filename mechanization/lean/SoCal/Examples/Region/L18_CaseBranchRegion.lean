/-
L18 (legal source program, region-allocation extension): only one `case`
branch introduces a region.

Purpose. The `Z` clause of a two-clause `case` opens its own region `R2`, the
`S` clause opens none. T-Case asks one output triple of both clauses; the
T-LetRegion masks `R2` out of the `Z` clause's outputs, so the two
clauses agree. The fixed-environment judgment (`SoCal.Legacy`) rejects this program:
`legacy_untypable : ¬ Legacy.Typable P b` and
`legacy_rejected : ¬ Legacy.Admitted P b`, from
(`Findings.CaseLetregion.typable_main_caseBindersUniform`: the `Z` clause binds
`R2`, the `S` clause none).

Listing: generated from `mechanization/examples/programs/L18.program.json` on its page (atoms `L, L1, L2, L3` = `aL, aL1, aL2, aL3`; regions `R, R1, R2` = `rR, rR1, rR2`; variables `n, q, m` = `vn, vq, vm`).
The program data is generated into `SoCal.Examples.Programs.L18`, with the symbols of `Region.Common` used by name.

Classification: legal source program. Proved: `admitted : Admitted P b`; a
ten-step run from `⟨Θ_{P;b}; ε; {L^R ↦ c₀}; e₀⟩` (`Θ_{P;b} = {R ↦ Nat}`) to
`locval(L^R)`: D-LetRegion allocates the fresh runtime region `F1` for `R1`,
the `case` selects the `Z` clause, whose D-LetRegion allocates a second fresh
runtime region `F2` for `R2`; the final `Θ` is `{R ↦ Nat, F1 ↦ Nat, F2 ↦ Nat}`
(`final_theta`); the final store `[(F1.ε[0], Z), (F2.ε[0], Z), (R.ε[0], Z)]`
(`final_store`); the traversal of `Nat` from the zero cursor at `R.ε` reads
`Z` at `R.ε[0]` (`result_reads`).

Type safety (`thm_type_safety`, through `TypableAt.initial` and
`TypableAt.final` of `Region.Common`, from `admitted`, the typing at the result
type `typableAt` and the zero cursor): `safe_initial`, the initial
configuration is well formed; `safe_final`, the configuration `run` reaches
extends `Θ_{P;b}`, is well formed, and is a value, hence final.
-/
import SoCal.Examples.Region.Common
import SoCal.Examples.Region.LegacyRejection
import SoCal.Examples.ClaimShapes
import SoCal.Examples.Programs.L18

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SoCal.Examples.Legal.L18

open SoCal SoCal.Examples.Region

@[simp] theorem b_R : b.R = rR := rfl
@[simp] theorem b_L : b.L = aL := rfl
@[simp] theorem b_τ : b.τ = tNat := rfl

/-- The `Z` clause is `scratch`'s template. -/
theorem eZ_eq : eZ = scratch rR2 tNat aL2 vq (.datacon kZ (Loc.root aL2 rR2) []) eR :=
  rfl
/-- The `case`, with the `S` clause's binder at region `r` (`R1`, or its runtime region). -/
def bodyAt (r : Region) : Expr := .case (.var vn) [.mk kZ [] eZ, .mk kS [(vm, ⟨tNat, Loc.root aL3 r⟩)] eS]
/-- The `case` is `bodyAt`'s template at `R1`. -/
theorem body_eq : body = bodyAt rR1 := rfl
/-- The main expression is `scratch`'s template. -/
theorem main_eq : main = scratch rR1 tNat aL1 vn (.datacon kZ (Loc.root aL1 rR1) []) body :=
  rfl

@[simp] theorem P_decls : P.decls = decls := rfl
@[simp] theorem P_funs : P.funs = [] := rfl
@[simp] theorem P_main : P.main = main := rfl

/-! ### Typing -/

noncomputable def D :
    HasType decls [] (Θb b) (bootJudg decls (Θb b) rR aL
      (wA (Θb b) (bootA decls (Θb b) rR aL) (constFam decls (Θb b) rR aL) aL ⟨rR, []⟩)
      (rootFamily decls (Θb b) aL rR \ {⟨aL, ⟨rR, []⟩⟩})
      (insert ⟨aL, ⟨rR, []⟩⟩ ∅) main ⟨tNat, Loc.root aL rR⟩ tNat) := by
  refine scratchR _ _ _ _ _ _ rR1 tNat aL1 vn _ _ tNat aL ⟨rR, []⟩ _
    (by simp [Θb, b, rR, rR1]) (bootR_fresh (by decide)) (bootA_fresh (by decide)) (by decide)
    (writeNullary _ _ _ _ _ _ kZ tNat aL1 ⟨rR1, []⟩ _ inC_Z (by simp) rfl
      (by rsimp) (by rsimp) (by rsimp) (by rsimp))
    (caseNatR _ _ _ _ _ _ _ _ _ vn (Loc.root aL1 rR1) eZ eS vm aL3 _ (by simp) (by simp)
      (by simp [Loc.root]) rfl ?fS (by simp [Loc.root, aL, aL3])
      (scratchR _ _ _ _ _ _ rR2 tNat aL2 vq _ _ tNat aL ⟨rR, []⟩ _ (by simp [Θb, rR, rR1, rR2])
        ?fR2 ?fA2 (by decide)
        (writeNullary _ _ _ _ _ _ kZ tNat aL2 ⟨rR2, []⟩ _ inC_Z (by simp) rfl
          (by rsimp) (by rsimp) (by rsimp) (by rsimp))
        (writeNullary _ _ _ _ _ _ kZ tNat aL ⟨rR, []⟩ _ inC_Z (by simp [Θb, rR, rR1, rR2]) rfl
          (by rsimp) (by rsimp) (by rsimp) (by rsimp)))
      (writeNullary _ _ _ _ _ _ kZ tNat aL ⟨rR, []⟩ _ inC_Z (by simp [Θb, rR, rR1]) rfl
        (by rsimp) (by rsimp) (by rsimp) (by rsimp)))
  case fS => exact fresh_A_scratchIn (bootA_fresh (by decide)) (by decide)
  case fR2 =>
    exact fresh_R_clause (fresh_R_scratchIn (bootR_fresh (by decide)) (by decide)) (by simp)
  case fA2 =>
    exact fresh_A_clause (fresh_A_scratchIn (bootA_fresh (by decide)) (by decide)) (by simp)

theorem typableAt : TypableAt P b ⟨tNat, Loc.root aL rR⟩ :=
  typableAt_nofun main b (by simp [main, body, bodyAt, eZ, eS, eR, scratch, Expr.locvals,
    Pat.listLocvals, Pat.locvals, Val.locvals]) tNat _ D

theorem typable : Typable P b := typableAt.typable

theorem admitted : Admitted P b :=
  ⟨consistent_nofun rfl _, by unfold DeclaredAnnotations; decide,
    by unfold SinglyBound; decide, typable⟩

/-! ### The run: ten steps -/

/-- The runtime region D-LetRegion allocates for `R1`. -/
def rF1 : Region := ⟨20⟩
/-- The runtime region D-LetRegion allocates for `R2`, in the `Z` clause. -/
def rF2 : Region := ⟨21⟩
/-- The fresh atoms D-LetLoc-Start picks for `L1` and `L2`. -/
def aF1 : Atom := ⟨20⟩
def aF2 : Atom := ⟨21⟩

def ρR : Pos := ⟨rR, []⟩
def ρ1 : Pos := ⟨rF1, []⟩
def ρ2 : Pos := ⟨rF2, []⟩

def Θ0 : Theta := Θb b
def Θ1 : Theta := Function.update Θ0 rF1 (some tNat)
def ΘF : Theta := Function.update Θ1 rF2 (some tNat)

theorem theta_eq : programTheta P b = Θ0 := programTheta_nofun _ _

@[simp] theorem Θ1_F1 : Θ1 rF1 = some tNat := by simp [Θ1]
@[simp] theorem ΘF_F2 : ΘF rF2 = some tNat := by simp [ΘF]
@[simp] theorem ΘF_R : ΘF rR = some tNat := by simp [ΘF, Θ1, Θ0, Θb, b, rR, rF1, rF2]

def M0 : MEnv := initM b c0
def M1 : MEnv := Function.update M0 (Loc.root aF1 rF1) (some c0)
def MF : MEnv := Function.update M1 (Loc.root aF2 rF2) (some c0)

def S1 : Store := [(⟨ρ1, 0⟩, kZ)]
def S2 : Store := [(⟨ρ1, 0⟩, kZ), (⟨ρ2, 0⟩, kZ)]
def SFin : Store := [(⟨ρ1, 0⟩, kZ), (⟨ρ2, 0⟩, kZ), (⟨ρR, 0⟩, kZ)]

/-- The main expression after D-LetRegion (`R1 ↦ F1`). -/
def e1 : Expr :=
  .letloc (Loc.root aL1 rF1) (.start rF1 tNat)
    (.letE vn ⟨tNat, Loc.root aL1 rF1⟩ (.datacon kZ (Loc.root aL1 rF1) []) (bodyAt rF1))
def e2 : Expr := .letE vn ⟨tNat, Loc.root aF1 rF1⟩ (.datacon kZ (Loc.root aF1 rF1) []) (bodyAt rF1)
def e3 : Expr := .letE vn ⟨tNat, Loc.root aF1 rF1⟩ (.val (.locval (Loc.root aF1 rF1))) (bodyAt rF1)
def pats1 : List Pat := [.mk kZ [] eZ, .mk kS [(vm, ⟨tNat, Loc.root aL3 rF1⟩)] eS]
def e4 : Expr := .case (.locval (Loc.root aF1 rF1)) pats1
/-- The `Z` clause after D-LetRegion (`R2 ↦ F2`). -/
def e6 : Expr :=
  .letloc (Loc.root aL2 rF2) (.start rF2 tNat)
    (.letE vq ⟨tNat, Loc.root aL2 rF2⟩ (.datacon kZ (Loc.root aL2 rF2) []) eR)
def e7 : Expr := .letE vq ⟨tNat, Loc.root aF2 rF2⟩ (.datacon kZ (Loc.root aF2 rF2) []) eR
def e8 : Expr := .letE vq ⟨tNat, Loc.root aF2 rF2⟩ (.val (.locval (Loc.root aF2 rF2))) eR
def vFin : Expr := .val (.locval (Loc.root aL rR))

local macro "esimp" : tactic => `(tactic| simp [Ctx.fill, RegRen.expr, RegRen.loc, RegRen.pos,
  Region.rename, AtomRen.expr, AtomRen.loc, Atom.rename, Loc.mapAtom, Expr.mapLocs,
  Pat.listMapLocs, Pat.mapLocs, LocExpr.mapLocs, Val.mapLocs, LTy.mapLoc, Loc.root,
  Expr.subst1, Expr.substVec, Expr.substV, Pat.listSubstV, Pat.substV, Val.substV, vecSubst,
  dropVars, rangeVars, Expr.freeVars, Pat.listFreeVars, Pat.freeVars, Val.vars, renameBinders,
  overlay, Atom.renameVec, main, body, bodyAt, scratch, eZ, eS, eR, e1, e2, e3, e4, e6, e7, e8, pats1,
  rR, rR1, rR2, rF1, rF2, aL, aL1, aL2, aL3, aF1, aF2, vn, vq, vm])

local macro "msimp" : tactic => `(tactic| simp [M0, M1, MF, initM, c0, cN, Function.update_apply,
  Loc.root, ρR, ρ1, ρ2, rR, rF1, rF2, aL, aF1, aF2, Loc.mk.injEq, Pos.mk.injEq])

/-- 1. D-LetRegion: `R1` is renamed to the fresh runtime region `F1`; `Θ` gains `F1 ↦ Nat`. -/
theorem step1 : Nonempty (Step decls [] Θ0 [] M0 main Θ1 [] M0 e1) :=
  step_eq (Step.ctx .hole _ _ _ main _ _ _ _
    (BStep.letRegion Θ0 [] M0 rR1 tNat _ rF1
      ⟨by simp [Store.regions], notin_initM_r (by decide), by decide, by simp [funsRegions],
        by simp [Θ0, Θb, b, rR, rF1]⟩ (by open_region))) rfl rfl (by esimp)

/-- 2. D-LetLoc-Start: `L1` becomes the fresh `F1`, at the zero cursor. -/
theorem step2 : Nonempty (Step decls [] Θ1 [] M0 e1 Θ1 [] M1 e2) :=
  step_eq (Step.ctx .hole _ _ _ e1 _ _ _ _
    (BStep.letLocStart Θ1 [] M0 aL1 rF1 tNat _ aF1 c0 Θ1_F1 (hzero _)
      ⟨notin_initM_a (by decide), by decide, by simp [funsAtoms]⟩ (by open_atom))) rfl rfl (by esimp)

/-- 3. D-DataConstructor: `Z` at `F1^{F1}`, cell `F1.ε[0]`. -/
theorem step3 : Nonempty (Step decls [] Θ1 [] M1 e2 Θ1 S1 M1 e3) :=
  step_eq (Step.ctx (.letC vn ⟨tNat, Loc.root aF1 rF1⟩ .hole (bodyAt rF1)) _ _ _
    (.datacon kZ (Loc.root aF1 rF1) []) _ _ _ _
    (BStep.dataCon Θ1 [] M1 kZ (Loc.root aF1 rF1) [] 0 (fun _ => none)
      (mres Θ1_F1 (by msimp)))) rfl rfl rfl

/-- 4. D-Let-Val for `n`. -/
theorem step4 : Nonempty (Step decls [] Θ1 S1 M1 e3 Θ1 S1 M1 e4) :=
  step_eq (Step.ctx .hole _ _ _ e3 _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))) rfl rfl (by esimp)

theorem huniq : ∀ (K : Con) (κ κ' : ℕ) bs bs' e e', pats1[κ]? = some (.mk K bs e) →
    pats1[κ']? = some (.mk K bs' e') → κ' = κ := by
  intro K κ κ' bs bs' e e' h h'
  rcases κ with _ | _ | κ <;> rcases κ' with _ | _ | κ' <;>
    simp [pats1, kZ, kS] at h h' <;> first | rfl | skip
  all_goals (obtain ⟨rfl, -, -⟩ := h; obtain ⟨h', -, -⟩ := h'; exact absurd h' (by decide))

/-- 5. D-Case: the tag at `F1.ε[0]` is `Z`; the `Z` clause is selected. -/
theorem step5 : Nonempty (Step decls [] Θ1 S1 M1 e4 Θ1 S1 M1 eZ) :=
  step_eq (Step.ctx .hole _ _ _ e4 _ _ _ _
    (BStep.case (hwo := by decide) (hpos := by case_pos) Θ1 S1 M1 (Loc.root aF1 rF1) pats1 0 (fun _ => none) kZ tNat [] 0 [] eZ 0 0
      (fun _ => c0) (fun j => j.elim0) (fun j => j.elim0) (fun _ => cN 1) []
      (mres Θ1_F1 (by msimp)) ⟨0, rfl⟩ inC_Z rfl
      (fun κ' bs' e' h => huniq kZ 0 κ' _ _ _ _ rfl h) rfl
      (fun h hh _ => absurd hh (by simp)) rfl rfl rfl (fun j => j.elim0) (fun j => j.elim0)
      (fun j => j.elim0) rfl (fun k => k.elim0) rfl List.nodup_nil
      (fun a ha => absurd ha (by simp)) (by decide) (by decide) (by decide) (by decide) (by open_case)))
    rfl (by simp [MEnv.extendList]) (by esimp)

/-- 6. D-LetRegion in the `Z` clause: `R2` is renamed to the fresh runtime
region `F2`, distinct from `F1`; `Θ` gains `F2 ↦ Nat`. -/
theorem step6 : Nonempty (Step decls [] Θ1 S1 M1 eZ ΘF S1 M1 e6) :=
  step_eq (Step.ctx .hole _ _ _ eZ _ _ _ _
    (BStep.letRegion Θ1 S1 M1 rR2 tNat _ rF2
      ⟨by simp [Store.regions, S1, ρ1, rF1, rF2],
        notin_M_update_r (notin_initM_r (by decide)) (by simp [Loc.root, rF1, rF2]),
        by decide, by simp [funsRegions],
        by simp [Θ1, Θ0, Θb, b, rR, rF1, rF2]⟩ (by open_region))) rfl rfl (by esimp)

/-- 7. D-LetLoc-Start: `L2` becomes the fresh `F2`. -/
theorem step7 : Nonempty (Step decls [] ΘF S1 M1 e6 ΘF S1 MF e7) :=
  step_eq (Step.ctx .hole _ _ _ e6 _ _ _ _
    (BStep.letLocStart ΘF S1 M1 aL2 rF2 tNat _ aF2 c0 ΘF_F2 (hzero _)
      ⟨notin_M_update (notin_initM_a (by decide)) (by decide), by decide,
        by simp [funsAtoms]⟩ (by open_atom))) rfl rfl (by esimp)

/-- 8. D-DataConstructor: `Z` at `F2^{F2}`, cell `F2.ε[0]`. -/
theorem step8 : Nonempty (Step decls [] ΘF S1 MF e7 ΘF S2 MF e8) :=
  step_eq (Step.ctx (.letC vq ⟨tNat, Loc.root aF2 rF2⟩ .hole eR) _ _ _
    (.datacon kZ (Loc.root aF2 rF2) []) _ _ _ _
    (BStep.dataCon ΘF S1 MF kZ (Loc.root aF2 rF2) [] 0 (fun _ => none)
      (mres ΘF_F2 (by msimp)))) rfl rfl rfl

/-- 9. D-Let-Val for `q` (unused). -/
theorem step9 : Nonempty (Step decls [] ΘF S2 MF e8 ΘF S2 MF eR) :=
  step_eq (Step.ctx .hole _ _ _ e8 _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))) rfl rfl (by esimp)

/-- 10. D-DataConstructor: `Z` at `L^R`, cell `R.ε[0]`. -/
theorem step10 : Nonempty (Step decls [] ΘF S2 MF eR ΘF SFin MF vFin) :=
  step_eq (Step.ctx .hole _ _ _ eR _ _ _ _
    (BStep.dataCon ΘF S2 MF kZ (Loc.root aL rR) [] 0 (fun _ => none)
      (mres ΘF_R (by msimp)))) rfl rfl rfl

/-- The run, in exactly 10 steps. -/
theorem run_steps : SoCal.Exec.NSteps P.decls P.funs 10 (programTheta P b) [] (initM b c0) P.main
    ΘF SFin MF vFin := by
  rw [theta_eq]
  exact .succ step1 <| .succ step2 <| .succ step3 <| .succ step4 <| .succ step5 <|
    .succ step6 <| .succ step7 <| .succ step8 <| .succ step9 <| .succ step10 <|
    .zero _ _ _ _

/-- The run from the initial configuration `⟨Θ_{P;b}; ε; {L^R ↦ c₀}; e₀⟩`
to the value `locval(L^R)`: ten steps. -/
theorem run : MultiStep P.decls P.funs (programTheta P b) [] (initM b c0) P.main
    ΘF SFin MF vFin :=
  run_steps.multi

/-- The final store: `Z` in the runtime region of `R1`, `Z` in that of `R2`,
and the result `Z` at `R.ε[0]`. -/
theorem final_store :
    SFin = [(⟨⟨rF1, []⟩, 0⟩, kZ), (⟨⟨rF2, []⟩, 0⟩, kZ), (⟨⟨rR, []⟩, 0⟩, kZ)] := rfl

/-- The final `Θ` is `{R ↦ Nat, F1 ↦ Nat, F2 ↦ Nat}`: it extends `Θ_{P;b}`, and
the two runtime regions are new, distinct keys. -/
theorem final_theta : Theta.Ext (programTheta P b) ΘF ∧ programTheta P b rF1 = none ∧
    programTheta P b rF2 = none ∧ rF1 ≠ rF2 ∧
    ∀ R τ, ΘF R = some τ ↔ (R = rR ∨ R = rF1 ∨ R = rF2) ∧ τ = tNat := by
  rw [theta_eq]
  refine ⟨fun R τ h => ?_, by simp [Θ0, Θb, b, rR, rF1], by simp [Θ0, Θb, b, rR, rF2],
    by decide, fun R τ => ?_⟩
  · have hR : R = rR := by by_contra hne; simp [Θ0, Θb, b, hne] at h
    subst hR; simp [Θ0, Θb, b] at h; subst h; exact ΘF_R
  · by_cases h2 : R = rF2
    · subst h2; simp [ΘF, eq_comm]
    · by_cases h1 : R = rF1
      · subst h1; simp [ΘF, Θ1, eq_comm, rF1, rF2]
      · by_cases h0 : R = rR
        · subst h0; simp [ΘF, Θ1, Θ0, Θb, b, eq_comm, rR, rF1, rF2]
        · simp [ΘF, Θ1, Θ0, Θb, b, h0, h1, h2]

/-- The result's traversal: `Nat` from the zero cursor at `R.ε` reads `Z` at `R.ε[0]`. -/
def vwfResult : VWF decls SFin ρR c0 tNat (cN 1) := vwfNullary SFin ρR 0 tNat kZ inC_Z ⟨2, rfl⟩

theorem result_reads : Nonempty (VWF decls SFin ρR c0 tNat (cN 1)) ∧
    vwfResult.reads = {⟨ρR, 0⟩} ∧ Holds SFin ρR 0 kZ :=
  ⟨⟨vwfResult⟩, by simp [vwfResult, vwfNullary, VWF.reads], ⟨2, rfl⟩⟩

/-! ### Type safety (`thm_type_safety`, via `TypableAt.initial`, `TypableAt.final`) -/

/-- The initial configuration `⟨Θ_{P;b}; ε; {L^R ↦ c₀}; e₀⟩` is well formed
at the result type `Nat` (lem:initial-cfgwf, read off thm:type-safety), from
`admitted` and the zero cursor. -/
theorem safe_initial : CfgWF P.decls P.funs (programTheta P b) b [] (initM b c0) P.main tNat :=
  typableAt.initial admitted (hzero _)

/-- thm:type-safety at `run`: the configuration it reaches extends `Θ_{P;b}`,
is well formed at `Nat`, and, being a value, is final. -/
theorem safe_final : Theta.Ext (programTheta P b) ΘF ∧
    CfgWF P.decls P.funs ΘF b SFin MF vFin tNat ∧ vFin.IsVal :=
  typableAt.final admitted (hzero _) run trivial

/-! ### Rejection by the fixed-environment judgment (`SoCal.Legacy`) -/

/-- No T-Program derivation of the fixed-environment judgment `Legacy.HasType` exists, at
any outputs and located type: the fixed-environment T-Case types every clause at one
output allocation environment, and the fixed-environment T-LetRegion adds its region to
it for good, so every clause of a `case` binds the same regions
(`Findings.CaseLetregion.typable_main_caseBindersUniform`); here the
`Z` clause binds `R2` and the `S` clause binds none. -/
theorem legacy_untypable : ¬ Legacy.Typable P b := by
  intro h
  have hu := Findings.CaseLetregion.typable_main_caseBindersUniform h (by
    simp [P, main, body, bodyAt, eZ, eS, eR, scratch,
      Findings.CaseLetregion.Expr.ClausesNonempty, Findings.CaseLetregion.Pat.listClausesNonempty,
      Findings.CaseLetregion.Pat.ClausesNonempty])
  simp [P, main, body, bodyAt, eZ, eS, eR, scratch,
    Findings.CaseLetregion.Expr.CaseBindersUniform,
    Findings.CaseLetregion.Pat.listCaseBindersUniform,
    Findings.CaseLetregion.Pat.CaseBindersUniform, Pat.regionBinders, Expr.regionBinders] at hu

/-- Rejected by the fixed-environment source-admission predicate `Legacy.Admitted`,
whose last conjunct is `Legacy.Typable` (`legacy_untypable`). -/
theorem legacy_rejected : ¬ Legacy.Admitted P b := fun h => legacy_untypable h.2.2.2

/-! ### The catalog's claims

Each theorem below states one claim of `mechanization/examples/programs/L18.claims.json` in the
shape `SoCal.Examples.Claim` gives its kind; `SoCal.Examples.Programs.Claims` (generated) checks it
against the claims file. Admission is `admitted` itself. -/

section claims

open SoCal.Exec

/-- Claim `L18.execution`: the run `run_steps` reaches `locval(L^R)` in exactly 10 steps; its final
store `SFin` (`final_store`) has 3 events in all, writes no address twice, has these events at `R`
(the bootstrap region; the others are in the regions the run allocated), and reads `Z` from `R.ε`
(`vwfResult`): one final configuration. -/
theorem claim_execution : Claim.ExecStepsStore P b 10 3
    [(⟨⟨rR, []⟩, 0⟩, kZ)]
    (.node kZ []) :=
  ⟨c0, hzero _, _, _, _, run_steps, rfl, rfl, by decide, _, vwfResult, rfl⟩

/-- Claim `L18.type-safety`: `thm_type_safety` from the initial configuration. -/
theorem claim_type_safety : Claim.TypeSafety P b := Claim.TypeSafety.of_admitted admitted (hzero _)

end claims

end SoCal.Examples.Legal.L18
