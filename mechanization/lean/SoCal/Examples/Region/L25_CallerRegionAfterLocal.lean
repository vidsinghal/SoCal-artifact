/-
L25 (legal source program, region-allocation extension): a result in an
enclosing region after a local allocation.

Purpose. The inner scope allocates `R3 : U`, then writes its result into
`L5^R2`, a location of the enclosing scope's region, which outlives `R3`: the
inner `letregion`'s result lies outside its own region (T-LetRegion's
`R ≠ R'`). The outer scope's annotation `Nat` differs from the program's
result type `U`. (L22's first call is the function-level form: the callee
writes into its caller's region after its own allocation.) The fixed-environment
judgment (`SoCal.Legacy`) rejects the program:
`legacy_untypable : ¬ Legacy.Typable P b` and
`legacy_rejected : ¬ Legacy.Admitted P b` (T-Let types the inner scope at
`Nat@L5^R2`, and that judgment's T-LetRegion premise `hty` equates that with its annotation
`U`).

Listing: generated from `mechanization/examples/programs/L25.program.json` on its page (atoms `L, L5, L6` = `aL, aL5, aL6`; regions `R, R2, R3` = `rR, rR2, rR3`; variables `q, p` = `vq, vp`).
The program data is generated into `SoCal.Examples.Programs.L25`, with the symbols of `Region.Common` used by name.

Classification: legal source program. Proved: `admitted : Admitted P b`; a
nine-step run from `⟨Θ_{P;b}; ε; {L^R ↦ c₀}; e₀⟩` (`Θ_{P;b} = {R ↦ U}`) to
`locval(L^R)`, allocating `F2 ↦ Nat` and, inside the `let`'s bound expression,
`F3 ↦ U`; final `Θ = {R ↦ U, F2 ↦ Nat, F3 ↦ U}` (`final_theta`); final store
`[(F3.ε[0], MkU), (F2.ε[0], Z), (R.ε[0], MkU)]` (`final_store`): the inner
scope's result `Z` sits in the enclosing region `F2`; traversals read `MkU` at
`R.ε[0]` and `Z` at `F2.ε[0]` (`result_reads`).

Type safety (`thm_type_safety`, through `TypableAt.initial` and
`TypableAt.final` of `Region.Common`, from `admitted`, the typing at the result
type `typableAt` and the zero cursor): `safe_initial`, the initial
configuration is well formed; `safe_final`, the configuration `run` reaches
extends `Θ_{P;b}`, is well formed, and is a value, hence final.
-/
import SoCal.Examples.Region.Common
import SoCal.Examples.Region.LegacyRejection
import SoCal.Examples.ClaimShapes
import SoCal.Examples.Programs.L25

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SoCal.Examples.Legal.L25

open SoCal SoCal.Examples.Region

@[simp] theorem b_R : b.R = rR := rfl
@[simp] theorem b_L : b.L = aL := rfl
@[simp] theorem b_τ : b.τ = tU := rfl

/-- The inner scope, its result written at `r5^{r2}` (`L5^R2`, or its runtime renaming). -/
def innerAt (a5 : Atom) (r2 : Region) : Expr :=
  scratch rR3 tU aL6 vp (.datacon kMkU (Loc.root aL6 rR3) []) (.datacon kZ (Loc.root a5 r2) [])
/-- The inner scope is `innerAt`'s template at `L5^R2`. -/
theorem inner_eq : inner = innerAt aL5 rR2 := rfl
/-- The main expression is `scratch`'s template. -/
theorem main_eq : main = scratch rR2 tNat aL5 vq inner eR := rfl

@[simp] theorem P_decls : P.decls = decls := rfl
@[simp] theorem P_funs : P.funs = [] := rfl
@[simp] theorem P_main : P.main = main := rfl

/-! ### Typing -/

noncomputable def D :
    HasType decls [] (Θb b) (bootJudg decls (Θb b) rR aL
      (wA (Θb b) (bootA decls (Θb b) rR aL) (constFam decls (Θb b) rR aL) aL ⟨rR, []⟩)
      (rootFamily decls (Θb b) aL rR \ {⟨aL, ⟨rR, []⟩⟩})
      (insert ⟨aL, ⟨rR, []⟩⟩ ∅) main ⟨tU, Loc.root aL rR⟩ tU) :=
  scratchR _ _ _ _ _ _ rR2 tNat aL5 vq _ _ tU aL ⟨rR, []⟩ _ (by simp [Θb, b, rR, rR1, rR2, rR3])
    (bootR_fresh (by decide)) (bootA_fresh (by decide)) (by decide)
    (scratchR _ _ _ _ _ _ rR3 tU aL6 vp _ _ tNat aL5 ⟨rR2, []⟩ _ (by simp [Θb, b, rR, rR1, rR2, rR3])
      (fresh_R_startIn (bootR_fresh (by decide)) (by decide))
      (fresh_A_startIn (bootA_fresh (by decide)) (by decide)) (by decide)
      (writeNullary _ _ _ _ _ _ kMkU tU aL6 ⟨rR3, []⟩ _ inC_MkU (by simp) rfl
        (by rsimp) (by rsimp) (by rsimp) (by rsimp))
      (writeNullary _ _ _ _ _ _ kZ tNat aL5 ⟨rR2, []⟩ _ inC_Z (by simp [Θb, b, rR, rR1, rR2, rR3]) rfl
        (by rsimp) (by rsimp) (by rsimp) (by rsimp)))
    (writeNullary _ _ _ _ _ _ kMkU tU aL ⟨rR, []⟩ _ inC_MkU (by simp [Θb, b, rR, rR1, rR2, rR3]) rfl
      (by rsimp) (by rsimp) (by rsimp) (by rsimp))

theorem typableAt : TypableAt P b ⟨tU, Loc.root aL rR⟩ :=
  typableAt_nofun main b (by simp [main, inner, innerAt, eR, scratch, Expr.locvals]) tU _ D

theorem typable : Typable P b := typableAt.typable

theorem admitted : Admitted P b :=
  ⟨consistent_nofun rfl _, by unfold DeclaredAnnotations; decide,
    by unfold SinglyBound; decide, typable⟩

/-! ### The run: nine steps -/

def rF2 : Region := ⟨20⟩
def rF3 : Region := ⟨21⟩
def aF5 : Atom := ⟨20⟩
def aF6 : Atom := ⟨21⟩

def ρR : Pos := ⟨rR, []⟩
def ρ2 : Pos := ⟨rF2, []⟩
def ρ3 : Pos := ⟨rF3, []⟩

def Θ0 : Theta := Θb b
def Θ1 : Theta := Function.update Θ0 rF2 (some tNat)
def ΘF : Theta := Function.update Θ1 rF3 (some tU)

theorem theta_eq : programTheta P b = Θ0 := programTheta_nofun _ _

@[simp] theorem Θ1_F2 : Θ1 rF2 = some tNat := by simp [Θ1]
@[simp] theorem ΘF_F2 : ΘF rF2 = some tNat := by simp [ΘF, Θ1, rF2, rF3]
@[simp] theorem ΘF_F3 : ΘF rF3 = some tU := by simp [ΘF]
@[simp] theorem ΘF_R : ΘF rR = some tU := by simp [ΘF, Θ1, Θ0, Θb, b, rR, rF2, rF3]

def M0 : MEnv := initM b c0
def M1 : MEnv := Function.update M0 (Loc.root aF5 rF2) (some c0)
def MF : MEnv := Function.update M1 (Loc.root aF6 rF3) (some c0)

def S1 : Store := [(⟨ρ3, 0⟩, kMkU)]
def S2 : Store := [(⟨ρ3, 0⟩, kMkU), (⟨ρ2, 0⟩, kZ)]
def SFin : Store := [(⟨ρ3, 0⟩, kMkU), (⟨ρ2, 0⟩, kZ), (⟨ρR, 0⟩, kMkU)]

def l5 : Loc := Loc.root aF5 rF2
def tq : LTy := ⟨tNat, l5⟩
def e1 : Expr :=
  .letloc (Loc.root aL5 rF2) (.start rF2 tNat)
    (.letE vq ⟨tNat, Loc.root aL5 rF2⟩ (innerAt aL5 rF2) eR)
def e2 : Expr := .letE vq tq (innerAt aF5 rF2) eR
def i3 : Expr :=
  .letloc (Loc.root aL6 rF3) (.start rF3 tU)
    (.letE vp ⟨tU, Loc.root aL6 rF3⟩ (.datacon kMkU (Loc.root aL6 rF3) []) (.datacon kZ l5 []))
def e3 : Expr := .letE vq tq i3 eR
def i4 : Expr := .letE vp ⟨tU, Loc.root aF6 rF3⟩ (.datacon kMkU (Loc.root aF6 rF3) []) (.datacon kZ l5 [])
def e4 : Expr := .letE vq tq i4 eR
def i5 : Expr := .letE vp ⟨tU, Loc.root aF6 rF3⟩ (.val (.locval (Loc.root aF6 rF3))) (.datacon kZ l5 [])
def e5 : Expr := .letE vq tq i5 eR
def e6 : Expr := .letE vq tq (.datacon kZ l5 []) eR
def e7 : Expr := .letE vq tq (.val (.locval l5)) eR
def vFin : Expr := .val (.locval (Loc.root aL rR))

local macro "esimp" : tactic => `(tactic| simp [Ctx.fill, RegRen.expr, RegRen.loc, RegRen.pos,
  Region.rename, AtomRen.expr, AtomRen.loc, Atom.rename, Loc.mapAtom, Expr.mapLocs,
  LocExpr.mapLocs, Val.mapLocs, LTy.mapLoc, Loc.root, Expr.subst1, Expr.substV, Val.substV,
  vecSubst, dropVars, rangeVars, Expr.freeVars, Val.vars, renameBinders, overlay, scratch,
  main, inner, innerAt, eR, l5, tq, e1, e2, i3, e3, i4, e4, i5, e5, e6, e7, rR, rR2, rR3, rF2, rF3,
  aL, aL5, aL6, aF5, aF6, vq, vp])

local macro "msimp" : tactic => `(tactic| simp [M0, M1, MF, initM, c0, cN, Function.update_apply,
  Loc.root, l5, rR, rF2, rF3, aL, aF5, aF6, Loc.mk.injEq, Pos.mk.injEq])

theorem step1 : Nonempty (Step decls [] Θ0 [] M0 main Θ1 [] M0 e1) :=
  step_eq (Step.ctx .hole _ _ _ main _ _ _ _
    (BStep.letRegion Θ0 [] M0 rR2 tNat _ rF2
      ⟨by simp [Store.regions], notin_initM_r (by decide), by decide, by simp [funsRegions],
        by simp [Θ0, Θb, b, rR, rF2]⟩ (by open_region))) rfl rfl (by esimp)

theorem step2 : Nonempty (Step decls [] Θ1 [] M0 e1 Θ1 [] M1 e2) :=
  step_eq (Step.ctx .hole _ _ _ e1 _ _ _ _
    (BStep.letLocStart Θ1 [] M0 aL5 rF2 tNat _ aF5 c0 Θ1_F2 (hzero _)
      ⟨notin_initM_a (by decide), by decide, by simp [funsAtoms]⟩ (by open_atom))) rfl rfl (by esimp)

/-- 3. D-LetRegion of the inner scope, inside the `let`'s bound expression. -/
theorem step3 : Nonempty (Step decls [] Θ1 [] M1 e2 ΘF [] M1 e3) :=
  step_eq (Step.ctx (.letC vq tq .hole eR) _ _ _ (innerAt aF5 rF2) _ _ _ _
    (BStep.letRegion Θ1 [] M1 rR3 tU _ rF3
      ⟨by simp [Store.regions],
        notin_M_update_r (notin_initM_r (by decide)) (by simp [Loc.root, rF2, rF3]),
        by decide, by simp [funsRegions], by simp [Θ1, Θ0, Θb, b, rR, rF2, rF3]⟩ (by open_region))) rfl rfl (by esimp)

theorem step4 : Nonempty (Step decls [] ΘF [] M1 e3 ΘF [] MF e4) :=
  step_eq (Step.ctx (.letC vq tq .hole eR) _ _ _ i3 _ _ _ _
    (BStep.letLocStart ΘF [] M1 aL6 rF3 tU _ aF6 c0 ΘF_F3 (hzero _)
      ⟨notin_M_update (notin_initM_a (by decide)) (by decide), by decide,
        by simp [funsAtoms]⟩ (by open_atom))) rfl rfl (by esimp)

theorem step5 : Nonempty (Step decls [] ΘF [] MF e4 ΘF S1 MF e5) :=
  step_eq (Step.ctx (.letC vq tq (.letC vp ⟨tU, Loc.root aF6 rF3⟩ .hole (.datacon kZ l5 [])) eR)
    _ _ _ (.datacon kMkU (Loc.root aF6 rF3) []) _ _ _ _
    (BStep.dataCon ΘF [] MF kMkU (Loc.root aF6 rF3) [] 0 (fun _ => none)
      (mres ΘF_F3 (by msimp)))) rfl rfl rfl

theorem step6 : Nonempty (Step decls [] ΘF S1 MF e5 ΘF S1 MF e6) :=
  step_eq (Step.ctx (.letC vq tq .hole eR) _ _ _ i5 _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide)))
    rfl rfl (by esimp)

/-- 7. D-DataConstructor: the inner scope's result `Z` at `F5^{F2}`, in the
enclosing scope's region. -/
theorem step7 : Nonempty (Step decls [] ΘF S1 MF e6 ΘF S2 MF e7) :=
  step_eq (Step.ctx (.letC vq tq .hole eR) _ _ _ (.datacon kZ l5 []) _ _ _ _
    (BStep.dataCon ΘF S1 MF kZ l5 [] 0 (fun _ => none) (mres ΘF_F2 (by msimp)))) rfl rfl rfl

theorem step8 : Nonempty (Step decls [] ΘF S2 MF e7 ΘF S2 MF eR) :=
  step_eq (Step.ctx .hole _ _ _ e7 _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))) rfl rfl (by esimp)

theorem step9 : Nonempty (Step decls [] ΘF S2 MF eR ΘF SFin MF vFin) :=
  step_eq (Step.ctx .hole _ _ _ eR _ _ _ _
    (BStep.dataCon ΘF S2 MF kMkU (Loc.root aL rR) [] 0 (fun _ => none)
      (mres ΘF_R (by msimp)))) rfl rfl rfl

/-- The run, in exactly 9 steps. -/
theorem run_steps : SoCal.Exec.NSteps P.decls P.funs 9 (programTheta P b) [] (initM b c0) P.main
    ΘF SFin MF vFin := by
  rw [theta_eq]
  exact .succ step1 <| .succ step2 <| .succ step3 <| .succ step4 <| .succ step5 <|
    .succ step6 <| .succ step7 <| .succ step8 <| .succ step9 <| .zero _ _ _ _

/-- The run from `⟨Θ_{P;b}; ε; {L^R ↦ c₀}; e₀⟩` to `locval(L^R)`: nine steps. -/
theorem run : MultiStep P.decls P.funs (programTheta P b) [] (initM b c0) P.main
    ΘF SFin MF vFin :=
  run_steps.multi

/-- The final store: `MkU` in `F3` (the inner scope), the inner scope's result
`Z` in `F2` (the enclosing scope), and the result `MkU` at `R.ε[0]`. -/
theorem final_store :
    SFin = [(⟨⟨rF3, []⟩, 0⟩, kMkU), (⟨⟨rF2, []⟩, 0⟩, kZ), (⟨⟨rR, []⟩, 0⟩, kMkU)] := rfl

/-- The final `Θ` is `Θ_{P;b}[F2 ↦ Nat][F3 ↦ U]`. -/
theorem final_theta : ΘF = Function.update (Function.update (programTheta P b) rF2 (some tNat))
    rF3 (some tU) ∧ programTheta P b rF2 = none ∧ programTheta P b rF3 = none := by
  rw [theta_eq]
  exact ⟨rfl, by simp [Θ0, Θb, b, rR, rF2], by simp [Θ0, Θb, b, rR, rF3]⟩

def vwfResult : VWF decls SFin ρR c0 tU (cN 1) := vwfNullary SFin ρR 0 tU kMkU inC_MkU ⟨2, rfl⟩
def vwfInner : VWF decls SFin ρ2 c0 tNat (cN 1) := vwfNullary SFin ρ2 0 tNat kZ inC_Z ⟨1, rfl⟩

theorem result_reads : vwfResult.reads = {⟨ρR, 0⟩} ∧ Holds SFin ρR 0 kMkU ∧
    vwfInner.reads = {⟨ρ2, 0⟩} ∧ Holds SFin ρ2 0 kZ :=
  ⟨by simp [vwfResult, vwfNullary, VWF.reads], ⟨2, rfl⟩,
    by simp [vwfInner, vwfNullary, VWF.reads], ⟨1, rfl⟩⟩

/-! ### Type safety (`thm_type_safety`, via `TypableAt.initial`, `TypableAt.final`) -/

/-- The initial configuration `⟨Θ_{P;b}; ε; {L^R ↦ c₀}; e₀⟩` is well formed
at the result type `U` (lem:initial-cfgwf, read off thm:type-safety), from
`admitted` and the zero cursor. -/
theorem safe_initial : CfgWF P.decls P.funs (programTheta P b) b [] (initM b c0) P.main tU :=
  typableAt.initial admitted (hzero _)

/-- thm:type-safety at `run`: the configuration it reaches extends `Θ_{P;b}`,
is well formed at `U`, and, being a value, is final. -/
theorem safe_final : Theta.Ext (programTheta P b) ΘF ∧
    CfgWF P.decls P.funs ΘF b SFin MF vFin tU ∧ vFin.IsVal :=
  typableAt.final admitted (hzero _) run trivial

/-! ### Rejection by the fixed-environment judgment (`SoCal.Legacy`) -/

/-- No T-Program derivation of the fixed-environment judgment `Legacy.HasType` exists, at
any outputs and located type: T-Let types the bound expression, the inner
`letregion R3 : U`, at the annotation `Nat@L5^R2`, and the fixed-environment
T-LetRegion's premise `hty` equates the annotation `U` with that result type,
so `Nat = U`. -/
theorem legacy_untypable : ¬ Legacy.Typable P b := by
  intro h
  obtain ⟨J, he, ⟨D⟩⟩ := LegacyRejection.typable_main h
  obtain ⟨-, J1, he1, -, ⟨D1⟩⟩ := LegacyRejection.region_inv D he
  obtain ⟨J2, he2, -, ⟨D2⟩⟩ := LegacyRejection.start_inv D1 he1
  obtain ⟨⟨J3, he3, ht3, ⟨D3⟩⟩, -⟩ := LegacyRejection.let_inv D2 he2
  obtain ⟨h4, -⟩ := LegacyRejection.region_inv D3 he3
  rw [ht3] at h4
  exact absurd h4 (by decide)

/-- Rejected by the fixed-environment source-admission predicate `Legacy.Admitted`,
whose last conjunct is `Legacy.Typable` (`legacy_untypable`). -/
theorem legacy_rejected : ¬ Legacy.Admitted P b := fun h => legacy_untypable h.2.2.2

/-! ### The catalog's claims

Each theorem below states one claim of `mechanization/examples/programs/L25.claims.json` in the
shape `SoCal.Examples.Claim` gives its kind; `SoCal.Examples.Programs.Claims` (generated) checks it
against the claims file. Admission is `admitted` itself. -/

section claims

open SoCal.Exec

/-- Claim `L25.execution`: the run `run_steps` reaches `locval(L^R)` in exactly 9 steps; its final
store `SFin` (`final_store`) has 3 events in all, writes no address twice, has these events at `R`
(the bootstrap region; the others are in the regions the run allocated), and reads `MkU` from `R.ε`
(`vwfResult`): one final configuration. -/
theorem claim_execution : Claim.ExecStepsStore P b 9 3
    [(⟨⟨rR, []⟩, 0⟩, kMkU)]
    (.node kMkU []) :=
  ⟨c0, hzero _, _, _, _, run_steps, rfl, rfl, by decide, _, vwfResult, rfl⟩

/-- Claim `L25.type-safety`: `thm_type_safety` from the initial configuration. -/
theorem claim_type_safety : Claim.TypeSafety P b := Claim.TypeSafety.of_admitted admitted (hzero _)

end claims

end SoCal.Examples.Legal.L25
