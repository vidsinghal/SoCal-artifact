/-
L21 (legal source program, region-allocation extension): a function allocates
a local region.

Purpose. `f`'s body opens a region `R3 : U`, writes a `MkU` there, and then
writes its result `Z` at its output location `L0^R0`, a region the caller
provides. T-FunctionDef types the body at the ambient `Θ_{P;b}`; `R3` is not
in `dom Θ_{P;b}` (`BRel` has no `letregion` family) and is covered lexically
by T-LetRegion; the masked outputs of the body are again `{R0 ↦ F_{L0}}`,
`N' = ∅`, `U' = {L0^R0}`. The scheme mentions no local region. The fixed-environment
judgment (`SoCal.Legacy`) rejects the program:
`legacy_untypable : ¬ Legacy.Typable P b` and
`legacy_rejected : ¬ Legacy.Admitted P b`, since its T-FunctionDef asks the
body's output allocation environment to be `bootA R0 L0` while its
T-LetRegion adds the key `R3` for good
(`LegacyRejection.typable_fun_letregion`).

Listing: generated from `mechanization/examples/programs/L21.program.json` on its page (atoms `L, L0, L7` = `aL, aL0, aL7`; regions `R, R0, R3` = `rR, rR0, rR3`; variables `f, p` = `vf, vp`).
The program data is generated into `SoCal.Examples.Programs.L21`, with the symbols of
`Region.Common` used by name.

Classification: legal source program. Proved: `admitted : Admitted P b`; a
six-step run from `⟨Θ_{P;b}; ε; {L^R ↦ c₀}; e₀⟩` (`Θ_{P;b} = {R ↦ Nat, R0 ↦ Nat}`) to
`locval(L^R)`: D-App freshens the body (the binder `R3` becomes the fresh
name `G3`, `L7` becomes `G7`, `p` becomes `g`) and instantiates `L0^R0` to
`L^R`; D-LetRegion then allocates the fresh runtime region `F3 ↦ U`; the final
`Θ` is `Θ_{P;b}[F3 ↦ U]` (`final_theta`); final store
`[(F3.ε[0], MkU), (R.ε[0], Z)]` (`final_store`); the traversal of `Nat` from
the zero cursor at `R.ε` reads `Z` (`result_reads`).

Type safety (`thm_type_safety`, through `TypableAt.initial` and
`TypableAt.final` of `Region.Common`, from `admitted`, the typing at the result
type `typableAt` and the zero cursor): `safe_initial`, the initial
configuration is well formed; `safe_final`, the configuration `run` reaches
extends `Θ_{P;b}`, is well formed, and is a value, hence final.
-/
import SoCal.Examples.Region.Common
import SoCal.Examples.Region.LegacyRejection
import SoCal.Examples.ClaimShapes
import SoCal.Examples.Programs.L21

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SoCal.Examples.Legal.L21

open SoCal SoCal.Examples.Region

@[simp] theorem b_R : b.R = rR := rfl
@[simp] theorem b_L : b.L = aL := rfl
@[simp] theorem b_τ : b.τ = tNat := rfl

/-- `f`'s body with its binders named `r3, a7, p` and its output location `out`. -/
def bodyAt (r3 : Region) (a7 : Atom) (p : Var) (out : Loc) : Expr :=
  scratch r3 tU a7 p (.datacon kMkU (Loc.root a7 r3) []) (.datacon kZ out [])

/-- The generated body is `bodyAt`'s template at the program's names. -/
theorem body_eq : body = bodyAt rR3 aL7 vp (Loc.root aL0 rR0) := rfl


@[simp] theorem P_decls : P.decls = decls := rfl
@[simp] theorem P_funs : P.funs = [fd] := rfl
@[simp] theorem P_main : P.main = main := rfl

/-! ### Typing -/

/-- `{R ↦ Nat, R0 ↦ Nat}`. -/
def Θf : Theta := Function.update (Θb b) rR0 (some tNat)
attribute [local simp] Θf

theorem consistent (main : Expr) : ConsistentAnnotations ⟨decls, [fd], main⟩ b := by
  intro R τ₁ τ₂ h₁ h₂
  simp [BRel, fd, sch0] at h₁ h₂
  rcases h₁ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases h₂ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl

theorem theta_eq (main : Expr) : programTheta ⟨decls, [fd], main⟩ b = Θf := by
  have hc := consistent main
  funext R
  by_cases h0 : R = rR0
  · subst h0
    exact (Region.programTheta_of hc (R := rR0) (τ := tNat)
      (.inl ⟨fd, List.mem_singleton_self _, rfl, rfl⟩)).trans (by simp [Θf])
  · by_cases h1 : R = rR
    · subst h1
      exact (Region.programTheta_of hc (R := rR) (τ := tNat) (.inr (.inr ⟨rfl, rfl⟩))).trans
        (by simp [Θf, Θb, rR, rR0])
    · rw [programTheta_none (fun τ hτ => by
        simp [BRel, fd, sch0] at hτ
        rcases hτ with ⟨h, -⟩ | ⟨h, -⟩
        · exact h0 (by rw [← h]; rfl)
        · exact h1 h)]
      simp [Θf, Θb, h0, h1]

theorem hfun (FD : List FunDecl) (hFD : FD = [fd]) : FunctionLookup FD vf sch0 [] body := by
  subst hFD
  exact ⟨fd, List.mem_singleton_self _, rfl, rfl, rfl, rfl, fun _ h _ => List.mem_singleton.1 h⟩

theorem entry_freshR {Θ : Theta} {R : Region} (h : rR0 ≠ R) :
    RegionFreshEnvs R (paramEnv [] []) {l | ∃ q ∈ sch0.quant.take 0, l = Loc.root q.1 q.2}
      (fun _ => none) (bootA decls Θ rR0 aL0) (rootFamily decls Θ aL0 rR0) ∅ :=
  ⟨by rintro ⟨x, t, hx, -⟩; simp [paramEnv] at hx, by simp [LocSet.regions], notin_cenv_empty_r,
    notin_occ_bootA h,
    notin_locset_r (fun l hl => by simp only [rootFamily, Set.mem_ofPred_eq] at hl; rw [hl.2.1]; exact h),
    by simp [LocSet.regions]⟩

theorem entry_freshA {Θ : Theta} {a : Atom} (h : aL0 ≠ a) :
    AtomFreshEnvs a (paramEnv [] []) {l | ∃ q ∈ sch0.quant.take 0, l = Loc.root q.1 q.2}
      (fun _ => none) (bootA decls Θ rR0 aL0) (rootFamily decls Θ aL0 rR0) ∅ :=
  ⟨by rintro ⟨x, t, hx, -⟩; simp [paramEnv] at hx, by simp [LocSet.atoms], notin_cenv_empty_a,
    notin_atoms_bootA h,
    notin_locset_a (fun l hl => by simp only [rootFamily, Set.mem_ofPred_eq] at hl; rw [hl.1]; exact h),
    by simp [LocSet.atoms]⟩

/-- T-FunctionDef for `f`, in any program whose functions are `[fd]`. -/
noncomputable def funOk (FD : List FunDecl) : FunOk decls FD Θf fd :=
  FunOk.tFun fd (rootFamily decls Θf aL0 rR0 \ {⟨aL0, ⟨rR0, []⟩⟩}) {Loc.root aL0 rR0}
    ⟨rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun _ => rfl⟩ (by simp [fd, sch0])
    List.nodup_nil
    (castOut (wA_const (Θ := Θf) (A := bootA decls Θf rR0 aL0) (F := constFam decls Θf rR0 aL0)
        (L := aL0) (ρ := ⟨rR0, []⟩) (τ := tNat) (by simp [bootA]) (Region.constFam_eq (τ := tNat) (by simp [Θf]))
        (by simp [Θf]) rfl)
      rfl (by simp [Loc.root])
      (scratchR _ _ _ _ _ _ rR3 tU aL7 vp _ _ tNat aL0 ⟨rR0, []⟩ _
        (by simp [Θf, Θb, rR, rR0, rR3]) (entry_freshR (by decide)) (entry_freshA (by decide))
        (by decide)
        (writeNullary _ _ _ _ _ _ kMkU tU aL7 ⟨rR3, []⟩ _ inC_MkU (by simp) rfl
          (by rsimp) (by rsimp) (by rsimp) (by rsimp))
        (writeNullary _ _ _ _ _ _ kZ tNat aL0 ⟨rR0, []⟩ _ inC_Z (by simp [Θf, rR0, rR3]) rfl
          (by rsimp) (by rsimp) (by rsimp) (by rsimp))))
    (by
      show rootFamily decls Θf aL0 rR0 ∩ _ = ∅
      rw [Region.rootFamily_eq (τ := tNat) (by simp [Θf])]; ext l; simp [Loc.root])
    rfl ⟨tNat, by simp [Θf, fd, sch0, Loc.root, rR0]⟩

theorem typableAt : TypableAt P b ⟨tNat, Loc.root aL rR⟩ :=
  typableAt_mk [fd] main b Θf (theta_eq main) (by simp [Θf, Θb, rR, rR0])
    (fun i => match i with | ⟨0, _⟩ => funOk _) (by simp)
    ⟨by simp [fd, body, bodyAt, scratch, Expr.locvals], by simp [main, Expr.locvals, Val.locvals]⟩ _ _ _
    (by intro l hl; simp at hl; subst hl; rfl)
    (app0 _ _ _ _ _ _ vf body aL ⟨rR, []⟩ (hfun _ rfl) (by simp [Θf, Θb, rR, rR0]) rfl
      (by rsimp) (by rsimp) (by rsimp))

theorem typable : Typable P b := typableAt.typable

theorem admitted : Admitted P b :=
  ⟨consistent _, by unfold DeclaredAnnotations; decide, by unfold SinglyBound; decide, typable⟩

/-! ### Freshen and the call -/

/-- Freshen of `f`'s body with the supply `(atoms [a7], regions [r3], vars [p])`:
`R3 ↦ r3`, `L7 ↦ a7`, `p ↦ p'`. -/
theorem freshen_body (a7 : Atom) (r3 : Region) (p : Var) :
    freshenE Ren.id ⟨[a7], [r3], [p]⟩ body =
      some (bodyAt r3 a7 p (Loc.root aL0 rR0), ⟨[], [], []⟩) := by
  simp [freshenE, body, bodyAt, scratch, Supply.takeRegion, Supply.takeAtom, Supply.takeVar,
    Ren.id, Ren.val, Ren.loc, Ren.lty, Ren.locExpr, LocExpr.mapLocs, Loc.root, LTy.mapLoc,
    Function.update_apply, rR3, rR0, aL7, aL0, vp]

theorem hshape0 : sch0.Shaped ([] : List Val).length :=
  ⟨rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun _ => rfl⟩

theorem hcons0 (l : Loc) : ∀ i κ (hi : i < sch0.quant.length) (hκ : κ < sch0.quant.length)
    (hi' : i < [l].length) (hκ' : κ < [l].length),
    sch0.quant[i].2 = sch0.quant[κ].2 → [l][i].pos = [l][κ].pos := by
  intro i κ hi hκ _ _ _; simp [sch0] at hi hκ; subst hi; subst hκ; rfl

/-- The instantiated, freshened body at a call `f [out] []` is the body with
binders `r3, a7, p` and output `out`. -/
theorem inst_body (a7 : Atom) (r3 : Region) (p : Var) (out : Loc) (hr : r3 ≠ rR0) :
    (LocSubst.expr ⟨sch0.quant, [out]⟩ (bodyAt r3 a7 p (Loc.root aL0 rR0))).substVec [] [] =
      bodyAt r3 a7 p out := by
  obtain ⟨oa, ⟨or, op⟩⟩ := out
  have hr' : ¬ ((⟨10⟩ : Region) = r3) := fun h => hr (by rw [← h]; rfl)
  simp [hr', LocSubst.expr, bodyAt, scratch, Expr.mapLocs, LocExpr.mapLocs, LocSubst.loc,
    LocSubst.targetPos, LocSubst.pairs, LocSubst.atomMap, Pos.extend, sch0, Loc.root, LTy.mapLoc,
    Val.mapLocs, Expr.substVec, Expr.substV, Val.substV, vecSubst, dropVars, rangeVars,
    Expr.freeVars, Val.vars, renameBinders, overlay, hr, rR0, aL0]

/-! ### The run: six steps -/

/-- Freshen's names at the call: `R3 ↦ G3`, `L7 ↦ G7`, `p ↦ g`. -/
def rG3 : Region := ⟨30⟩
def aG7 : Atom := ⟨30⟩
def vg : Var := ⟨30⟩
/-- The runtime region D-LetRegion allocates for `G3`, and the fresh atom for `G7`. -/
def rF3 : Region := ⟨20⟩
def aF7 : Atom := ⟨20⟩

def ρR : Pos := ⟨rR, []⟩
def ρ3 : Pos := ⟨rF3, []⟩

def ΘF : Theta := Function.update Θf rF3 (some tU)

@[simp] theorem ΘF_F3 : ΘF rF3 = some tU := by simp [ΘF]
@[simp] theorem ΘF_R : ΘF rR = some tNat := by simp [ΘF, Θf, Θb, b, rR, rF3, rR0]

def M0 : MEnv := initM b c0
def MF : MEnv := Function.update M0 (Loc.root aF7 rF3) (some c0)

def S1 : Store := [(⟨ρ3, 0⟩, kMkU)]
def SFin : Store := [(⟨ρ3, 0⟩, kMkU), (⟨ρR, 0⟩, kZ)]

def e1 : Expr := bodyAt rG3 aG7 vg (Loc.root aL rR)
def e2 : Expr :=
  .letloc (Loc.root aG7 rF3) (.start rF3 tU)
    (.letE vg ⟨tU, Loc.root aG7 rF3⟩ (.datacon kMkU (Loc.root aG7 rF3) [])
      (.datacon kZ (Loc.root aL rR) []))
def e3 : Expr :=
  .letE vg ⟨tU, Loc.root aF7 rF3⟩ (.datacon kMkU (Loc.root aF7 rF3) [])
    (.datacon kZ (Loc.root aL rR) [])
def e4 : Expr :=
  .letE vg ⟨tU, Loc.root aF7 rF3⟩ (.val (.locval (Loc.root aF7 rF3)))
    (.datacon kZ (Loc.root aL rR) [])
def e5 : Expr := .datacon kZ (Loc.root aL rR) []
def vFin : Expr := .val (.locval (Loc.root aL rR))

local macro "esimp" : tactic => `(tactic| simp [Ctx.fill, RegRen.expr, RegRen.loc, RegRen.pos,
  Region.rename, AtomRen.expr, AtomRen.loc, Atom.rename, Loc.mapAtom, Expr.mapLocs,
  LocExpr.mapLocs, Val.mapLocs, LTy.mapLoc, Loc.root, Expr.subst1, Expr.substV, Val.substV,
  vecSubst, dropVars, rangeVars, Expr.freeVars, Val.vars, renameBinders, overlay, bodyAt, scratch,
  e1, e2, e3, e4, e5, rR, rG3, rF3, aL, aG7, aF7, vg])

local macro "msimp" : tactic => `(tactic| simp [M0, MF, initM, c0, cN, Function.update_apply,
  Loc.root, ρR, ρ3, rR, rF3, aL, aF7, Loc.mk.injEq, Pos.mk.injEq])

/-- 1. D-App: `f [L^R] []`; Freshen renames `R3, L7, p` to `G3, G7, g`, and `σ`
sends `L0^R0 ↦ L^R`. -/
theorem step1 : Nonempty (Step decls [fd] Θf [] M0 main Θf [] M0 e1) :=
  step_eq (Step.ctx .hole _ _ _ main _ _ _ _
    (BStep.app Θf [] M0 vf [Loc.root aL rR] [] sch0 [] body _ _ _ (hfun _ rfl) hshape0 rfl rfl
      (hcons0 _)
      ⟨List.nodup_singleton _, List.nodup_singleton _, List.nodup_singleton _,
        by intro a ha; simp at ha; subst ha
           exact ⟨notin_initM_a (by decide), by decide, by decide⟩,
        by intro r hr; simp at hr; subst hr
           exact ⟨by simp [Store.regions], notin_initM_r (by decide), by decide, by decide,
             by simp [Θf, Θb, b, rR, rR0, rG3]⟩,
        by intro x hx; simp at hx; subst hx; exact ⟨by decide, by decide⟩⟩
      (freshen_body aG7 rG3 vg) (by decide) (by decide) (by decide)))
    rfl rfl (inst_body _ _ _ _ (by decide))

/-- 2. D-LetRegion: `G3` is renamed to the fresh runtime region `F3`; `Θ` gains `F3 ↦ U`. -/
theorem step2 : Nonempty (Step decls [fd] Θf [] M0 e1 ΘF [] M0 e2) :=
  step_eq (Step.ctx .hole _ _ _ e1 _ _ _ _
    (BStep.letRegion Θf [] M0 rG3 tU _ rF3
      ⟨by simp [Store.regions], notin_initM_r (by decide), by decide, by decide,
        by simp [Θf, Θb, b, rR, rR0, rF3]⟩ (by open_region))) rfl rfl (by esimp)

/-- 3. D-LetLoc-Start: `G7` becomes the fresh `F7`, at the zero cursor. -/
theorem step3 : Nonempty (Step decls [fd] ΘF [] M0 e2 ΘF [] MF e3) :=
  step_eq (Step.ctx .hole _ _ _ e2 _ _ _ _
    (BStep.letLocStart ΘF [] M0 aG7 rF3 tU _ aF7 c0 ΘF_F3 (hzero _)
      ⟨notin_initM_a (by decide), by decide, by decide⟩ (by open_atom))) rfl rfl (by esimp)

/-- 4. D-DataConstructor: `MkU` at `F7^{F3}`, cell `F3.ε[0]`. -/
theorem step4 : Nonempty (Step decls [fd] ΘF [] MF e3 ΘF S1 MF e4) :=
  step_eq (Step.ctx (.letC vg ⟨tU, Loc.root aF7 rF3⟩ .hole e5) _ _ _
    (.datacon kMkU (Loc.root aF7 rF3) []) _ _ _ _
    (BStep.dataCon ΘF [] MF kMkU (Loc.root aF7 rF3) [] 0 (fun _ => none)
      (mres ΘF_F3 (by msimp)))) rfl rfl rfl

/-- 5. D-Let-Val for `g` (unused). -/
theorem step5 : Nonempty (Step decls [fd] ΘF S1 MF e4 ΘF S1 MF e5) :=
  step_eq (Step.ctx .hole _ _ _ e4 _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))) rfl rfl (by esimp)

/-- 6. D-DataConstructor: `Z` at `L^R`, cell `R.ε[0]`. -/
theorem step6 : Nonempty (Step decls [fd] ΘF S1 MF e5 ΘF SFin MF vFin) :=
  step_eq (Step.ctx .hole _ _ _ e5 _ _ _ _
    (BStep.dataCon ΘF S1 MF kZ (Loc.root aL rR) [] 0 (fun _ => none)
      (mres ΘF_R (by msimp)))) rfl rfl rfl

/-- The run, in exactly 6 steps: the step lemmas above, counted. -/
theorem run_steps : SoCal.Exec.NSteps P.decls P.funs 6 (programTheta P b) [] (initM b c0) P.main
    ΘF SFin MF vFin := by
  rw [show programTheta P b = Θf from theta_eq main]
  exact .succ step1 <| .succ step2 <| .succ step3 <| .succ step4 <| .succ step5 <|
    .succ step6 <| .zero _ _ _ _

/-- The run from `⟨Θ_{P;b}; ε; {L^R ↦ c₀}; e₀⟩` to `locval(L^R)`: six steps. -/
theorem run : MultiStep P.decls P.funs (programTheta P b) [] (initM b c0) P.main
    ΘF SFin MF vFin :=
  run_steps.multi

/-- The final store: `MkU` in the callee's runtime region `F3`, and the result
`Z` at `R.ε[0]`. -/
theorem final_store : SFin = [(⟨⟨rF3, []⟩, 0⟩, kMkU), (⟨⟨rR, []⟩, 0⟩, kZ)] := rfl

/-- The final `Θ` is `Θ_{P;b}[F3 ↦ U]`, and `F3` was not in `dom Θ_{P;b}`. -/
theorem final_theta : ΘF = Function.update (programTheta P b) rF3 (some tU) ∧
    Theta.Ext (programTheta P b) ΘF ∧ programTheta P b rF3 = none := by
  rw [show programTheta P b = Θf from theta_eq main]
  refine ⟨rfl, fun R τ h => ?_, by simp [Θf, Θb, b, rR, rR0, rF3]⟩
  have : R ≠ rF3 := by rintro rfl; simp [Θf, Θb, b, rR, rR0, rF3] at h
  simpa [ΘF, Function.update_of_ne this] using h

def vwfResult : VWF decls SFin ρR c0 tNat (cN 1) := vwfNullary SFin ρR 0 tNat kZ inC_Z ⟨1, rfl⟩

theorem result_reads : Nonempty (VWF decls SFin ρR c0 tNat (cN 1)) ∧
    vwfResult.reads = {⟨ρR, 0⟩} ∧ Holds SFin ρR 0 kZ :=
  ⟨⟨vwfResult⟩, by simp [vwfResult, vwfNullary, VWF.reads], ⟨1, rfl⟩⟩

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
any outputs and located type: the fixed-environment T-FunctionDef types `f`'s body to the
output allocation environment `bootA R0 L0`, whose only key is `R0`, while the
body's `letregion R3` adds the key `R3`, which no fixed-environment rule removes
(`LegacyRejection.typable_fun_letregion`). -/
theorem legacy_untypable : ¬ Legacy.Typable P b := by
  intro h
  have := LegacyRejection.typable_fun_letregion h (fd := fd) (by simp) (by
    simp [fd, body, bodyAt, scratch, Findings.CaseLetregion.Expr.ClausesNonempty,
      Findings.CaseLetregion.Pat.listClausesNonempty, Findings.CaseLetregion.Pat.ClausesNonempty])
    rR3 (by simp [fd, body, bodyAt, scratch, Expr.regionBinders, Pat.regionBinders])
  simp [fd, sch0, rR3, rR0, Loc.root] at this

/-- Rejected by the fixed-environment source-admission predicate `Legacy.Admitted`,
whose last conjunct is `Legacy.Typable` (`legacy_untypable`). -/
theorem legacy_rejected : ¬ Legacy.Admitted P b := fun h => legacy_untypable h.2.2.2

/-! ### The catalog's claims

Each theorem below states one claim of `mechanization/examples/programs/L21.claims.json` in the
shape `SoCal.Examples.Claim` gives its kind; `SoCal.Examples.Programs.Claims` (generated) checks it
against the claims file. Admission is `admitted` itself. -/

section claims

open SoCal.Exec

/-- Claim `L21.execution`: the run `run_steps` reaches `locval(L^R)` in exactly 6 steps; its final
store `SFin` (`final_store`) has 2 events in all, writes no address twice, has these events at `R`
(the bootstrap region; the others are in the regions the run allocated), and reads `Z` from `R.ε`
(`vwfResult`): one final configuration. -/
theorem claim_execution : Claim.ExecStepsStore P b 6 2
    [(⟨⟨rR, []⟩, 0⟩, kZ)]
    (.node kZ []) :=
  ⟨c0, hzero _, _, _, _, run_steps, rfl, rfl, by decide, _, vwfResult, rfl⟩

/-- Claim `L21.type-safety`: `thm_type_safety` from the initial configuration. -/
theorem claim_type_safety : Claim.TypeSafety P b := Claim.TypeSafety.of_admitted admitted (hzero _)

end claims

end SoCal.Examples.Legal.L21
