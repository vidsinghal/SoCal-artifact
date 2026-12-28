/-
L22 (legal source program, region-allocation extension): a function with a
local region called twice.

Purpose. L21's `f` is called twice: first with its output in the caller's own
local region `R2`, then at the bootstrap location. Statically `f`'s body is
typed once; its local region `R3` is covered lexically and is not in
`Θ_{P;b}`. At run time each D-App freshens `R3` to a new name (Freshen), and
each D-LetRegion allocates a new runtime region: the two calls allocate
DISTINCT runtime regions, two distinct new keys of the final `Θ`. The callee
writes into its caller's region after its own local allocation. The fixed-environment
judgment (`SoCal.Legacy`) rejects the program, as it does L21:
`legacy_untypable : ¬ Legacy.Typable P b` and
`legacy_rejected : ¬ Legacy.Admitted P b`
(`LegacyRejection.typable_fun_letregion`: `f`'s body binds `R3`, not its result
region `R0`).

Listing: generated from `mechanization/examples/programs/L22.program.json` on its page (atoms `L, L0, L5, L7` = `aL, aL0, aL5, aL7`; regions `R, R0, R2, R3` = `rR, rR0, rR2, rR3`; variables `f, p, q` = `vf, vp, vq`).
The program data is generated into `SoCal.Examples.Programs.L22`, with the symbols of
`Region.Common` used by name.

Classification: legal source program. Proved: `admitted : Admitted P b`; a
fifteen-step run from `⟨Θ_{P;b}; ε; {L^R ↦ c₀}; e₀⟩` (`Θ_{P;b} = {R ↦ Nat, R0 ↦ Nat}`)
to `locval(L^R)`. D-LetRegion allocates `F2 ↦ Nat` for `R2`; the first call's
Freshen renames `R3` to `Ga`, and its D-LetRegion allocates `Fa ↦ U`; the
second call's Freshen renames `R3` to `Gb`, and its D-LetRegion allocates
`Fb ↦ U`. `two_calls_distinct_regions`: `Fa ≠ Fb`, both absent from
`Θ_{P;b}` and from each other's allocation point (`Fb` is absent from the `Θ`
at the second allocation, which already holds `Fa`), and both keys of the
final `Θ` at `U`. Final `Θ = Θ_{P;b}[F2 ↦ Nat][Fa ↦ U][Fb ↦ U]`
(`final_theta`); final store `[(Fa.ε[0], MkU), (F2.ε[0], Z), (Fb.ε[0], MkU),
(R.ε[0], Z)]` (`final_store`); traversals of `Nat` read `Z` at `R.ε[0]` and at
`F2.ε[0]` (`result_reads`).

Type safety (`thm_type_safety`, through `TypableAt.initial` and
`TypableAt.final` of `Region.Common`, from `admitted`, the typing at the result
type `typableAt` and the zero cursor): `safe_initial`, the initial
configuration is well formed; `safe_final`, the configuration `run` reaches
extends `Θ_{P;b}`, is well formed, and is a value, hence final.
-/
import SoCal.Examples.Region.L21_FunLocalRegion
import SoCal.Examples.Region.LegacyRejection
import SoCal.Examples.ClaimShapes
import SoCal.Examples.Programs.L22

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SoCal.Examples.Legal.L22

open SoCal SoCal.Examples.Region
open SoCal.Examples.Legal.L21 (fd body bodyAt b Θf funOk hfun theta_eq consistent freshen_body
  hshape0 hcons0 inst_body)

/-- The generated main expression is `scratch`'s template. -/
theorem main_eq : main = scratch rR2 tNat aL5 vq (.app vf [Loc.root aL5 rR2] [])
    (.app vf [Loc.root aL rR] []) := rfl

/-- The program file's bootstrap is L21's `b`. -/
theorem boot_eq : boot = b := rfl

@[simp] theorem P_decls : P.decls = decls := rfl
@[simp] theorem P_funs : P.funs = [fd] := rfl
@[simp] theorem P_main : P.main = main := rfl

attribute [local simp] Θf

/-! ### Typing -/

noncomputable def D : HasType decls [fd] Θf (bootJudg decls Θf rR aL
    (wA Θf (bootA decls Θf rR aL) (constFam decls Θf rR aL) aL ⟨rR, []⟩)
    (rootFamily decls Θf aL rR \ {⟨aL, ⟨rR, []⟩⟩}) (insert ⟨aL, ⟨rR, []⟩⟩ ∅) main
    ⟨tNat, ⟨aL, ⟨rR, []⟩⟩⟩ tNat) :=
  scratchR _ _ _ _ _ _ rR2 tNat aL5 vq _ _ tNat aL ⟨rR, []⟩ _
    (by simp [Θf, Θb, rR, rR0, rR2]) (bootR_fresh (by decide)) (bootA_fresh (by decide))
    (by decide)
    (castOut (wA_const (Θ := Function.update Θf rR2 (some tNat))
        (A := sA2 Θf (bootA decls Θf rR aL) rR2 tNat aL5)
        (F := constFam decls (Function.update Θf rR2 (some tNat)) rR2 aL5) (L := aL5)
        (ρ := ⟨rR2, []⟩) (τ := tNat) (by simp [sA2, AEnv.start]) (Region.constFam_eq (τ := tNat) (by simp)) (by simp)
        rfl).symm rfl rfl
      (app0 _ _ _ _ _ _ vf body aL5 ⟨rR2, []⟩ (hfun _ rfl) (by simp) rfl
        (by rsimp) (by rsimp) (by rsimp)))
    (castOut (wA_const (Θ := Function.update Θf rR2 (some tNat))
        (A := sA3 Θf (bootA decls Θf rR aL) rR2 tNat aL5)
        (F := constFam decls Θf rR aL) (L := aL) (ρ := ⟨rR, []⟩) (τ := tNat)
        (by simp [sA3, sA2, wA, AEnv.set, AEnv.start, AEnv.insertUnstarted, bootA, rR, rR2])
        (Region.constFam_eq (τ := tNat) (by simp [Θf, Θb, rR, rR0])) (by simp [Θf, Θb, rR, rR0, rR2]) rfl).symm rfl rfl
      (app0 _ _ _ _ _ _ vf body aL ⟨rR, []⟩ (hfun _ rfl) (by simp [Θf, Θb, rR, rR0, rR2]) rfl
        (by rsimp) (by rsimp) (by rsimp)))

theorem typableAt : TypableAt P b ⟨tNat, Loc.root aL rR⟩ :=
  typableAt_mk [fd] main b Θf (theta_eq main) (by simp [Θf, Θb, rR, rR0])
    (fun i => match i with | ⟨0, _⟩ => funOk _) (by simp)
    ⟨by simp [fd, body, bodyAt, scratch, Expr.locvals], by simp [main, scratch, Expr.locvals, Val.locvals]⟩
    _ _ _ (by intro l hl; simp at hl; subst hl; rfl) D

theorem typable : Typable P b := typableAt.typable

theorem admitted : Admitted P b :=
  ⟨consistent _, by unfold DeclaredAnnotations; decide, by unfold SinglyBound; decide, typable⟩

/-! ### The run: fifteen steps -/

/-- The runtime region of `R2`, and the fresh atom for `L5`. -/
def rF2 : Region := ⟨21⟩
def aF5 : Atom := ⟨21⟩
/-- The first call: Freshen's names `Ga, ga^atom, ga` for `R3, L7, p`; the
runtime region `Fa` and the fresh atom `aFa`. -/
def rGa : Region := ⟨30⟩
def aGa : Atom := ⟨30⟩
def vga : Var := ⟨30⟩
def rFa : Region := ⟨22⟩
def aFa : Atom := ⟨22⟩
/-- The second call: Freshen's names `Gb, …`; the runtime region `Fb`, atom `aFb`. -/
def rGb : Region := ⟨31⟩
def aGb : Atom := ⟨31⟩
def vgb : Var := ⟨31⟩
def rFb : Region := ⟨23⟩
def aFb : Atom := ⟨23⟩

def ρR : Pos := ⟨rR, []⟩
def ρ2 : Pos := ⟨rF2, []⟩
def ρa : Pos := ⟨rFa, []⟩
def ρb : Pos := ⟨rFb, []⟩

def Θ1 : Theta := Function.update Θf rF2 (some tNat)
def Θ2 : Theta := Function.update Θ1 rFa (some tU)
def ΘF : Theta := Function.update Θ2 rFb (some tU)

@[simp] theorem Θ1_F2 : Θ1 rF2 = some tNat := by simp [Θ1]
@[simp] theorem Θ2_Fa : Θ2 rFa = some tU := by simp [Θ2]
@[simp] theorem Θ2_F2 : Θ2 rF2 = some tNat := by simp [Θ2, Θ1, rF2, rFa]
@[simp] theorem ΘF_Fb : ΘF rFb = some tU := by simp [ΘF]
@[simp] theorem ΘF_R : ΘF rR = some tNat := by
  simp [ΘF, Θ2, Θ1, Θf, Θb, b, rR, rR0, rF2, rFa, rFb]

def M0 : MEnv := initM b c0
def M1 : MEnv := Function.update M0 (Loc.root aF5 rF2) (some c0)
def M2 : MEnv := Function.update M1 (Loc.root aFa rFa) (some c0)
def MF : MEnv := Function.update M2 (Loc.root aFb rFb) (some c0)

def S1 : Store := [(⟨ρa, 0⟩, kMkU)]
def S2 : Store := [(⟨ρa, 0⟩, kMkU), (⟨ρ2, 0⟩, kZ)]
def S3 : Store := [(⟨ρa, 0⟩, kMkU), (⟨ρ2, 0⟩, kZ), (⟨ρb, 0⟩, kMkU)]
def SFin : Store := [(⟨ρa, 0⟩, kMkU), (⟨ρ2, 0⟩, kZ), (⟨ρb, 0⟩, kMkU), (⟨ρR, 0⟩, kZ)]

/-- The second call, `f [L^R] []`. -/
def call2 : Expr := .app vf [Loc.root aL rR] []
def l5 : Loc := Loc.root aF5 rF2
def tq : LTy := ⟨tNat, l5⟩

def e1 : Expr :=
  .letloc (Loc.root aL5 rF2) (.start rF2 tNat)
    (.letE vq ⟨tNat, Loc.root aL5 rF2⟩ (.app vf [Loc.root aL5 rF2] []) call2)
def e2 : Expr := .letE vq tq (.app vf [l5] []) call2
def e3 : Expr := .letE vq tq (bodyAt rGa aGa vga l5) call2
/-- The first callee's body after its D-LetRegion (`Ga ↦ Fa`). -/
def ba4 : Expr :=
  .letloc (Loc.root aGa rFa) (.start rFa tU)
    (.letE vga ⟨tU, Loc.root aGa rFa⟩ (.datacon kMkU (Loc.root aGa rFa) []) (.datacon kZ l5 []))
def e4 : Expr := .letE vq tq ba4 call2
def ba5 : Expr := .letE vga ⟨tU, Loc.root aFa rFa⟩ (.datacon kMkU (Loc.root aFa rFa) []) (.datacon kZ l5 [])
def e5 : Expr := .letE vq tq ba5 call2
def ba6 : Expr := .letE vga ⟨tU, Loc.root aFa rFa⟩ (.val (.locval (Loc.root aFa rFa))) (.datacon kZ l5 [])
def e6 : Expr := .letE vq tq ba6 call2
def e7 : Expr := .letE vq tq (.datacon kZ l5 []) call2
def e8 : Expr := .letE vq tq (.val (.locval l5)) call2
def e10 : Expr := bodyAt rGb aGb vgb (Loc.root aL rR)
def e11 : Expr :=
  .letloc (Loc.root aGb rFb) (.start rFb tU)
    (.letE vgb ⟨tU, Loc.root aGb rFb⟩ (.datacon kMkU (Loc.root aGb rFb) [])
      (.datacon kZ (Loc.root aL rR) []))
def e12 : Expr :=
  .letE vgb ⟨tU, Loc.root aFb rFb⟩ (.datacon kMkU (Loc.root aFb rFb) []) (.datacon kZ (Loc.root aL rR) [])
def e13 : Expr :=
  .letE vgb ⟨tU, Loc.root aFb rFb⟩ (.val (.locval (Loc.root aFb rFb))) (.datacon kZ (Loc.root aL rR) [])
def e14 : Expr := .datacon kZ (Loc.root aL rR) []
def vFin : Expr := .val (.locval (Loc.root aL rR))

local macro "esimp" : tactic => `(tactic| simp [Ctx.fill, RegRen.expr, RegRen.loc, RegRen.pos,
  Region.rename, AtomRen.expr, AtomRen.loc, Atom.rename, Loc.mapAtom, Expr.mapLocs,
  LocExpr.mapLocs, Val.mapLocs, LTy.mapLoc, Loc.root, Expr.subst1, Expr.substV, Val.substV,
  vecSubst, dropVars, rangeVars, Expr.freeVars, Val.vars, renameBinders, overlay, bodyAt, scratch,
  main, call2, l5, tq, e1, e2, e3, ba4, e4, ba5, e5, ba6, e6, e7, e8, e10, e11, e12, e13, e14,
  rR, rR2, rF2, rGa, rFa, rGb, rFb, aL, aL5, aF5, aGa, aFa, aGb, aFb, vga, vgb, vq])

local macro "msimp" : tactic => `(tactic| simp [M0, M1, M2, MF, initM, c0, cN, Function.update_apply,
  Loc.root, l5, rR, rF2, rFa, rFb, aL, aF5, aFa, aFb, Loc.mk.injEq, Pos.mk.injEq])

theorem notin_M1_a {a : Atom} (h0 : aL ≠ a) (h1 : aF5 ≠ a) : a ∉ M1.atoms :=
  notin_M_update (notin_initM_a h0) h1
theorem notin_M2_a {a : Atom} (h0 : aL ≠ a) (h1 : aF5 ≠ a) (h2 : aFa ≠ a) : a ∉ M2.atoms :=
  notin_M_update (notin_M1_a h0 h1) h2
theorem notin_M1_r {r : Region} (h0 : rR ≠ r) (h1 : rF2 ≠ r) : r ∉ M1.regions :=
  notin_M_update_r (notin_initM_r h0) h1
theorem notin_M2_r {r : Region} (h0 : rR ≠ r) (h1 : rF2 ≠ r) (h2 : rFa ≠ r) : r ∉ M2.regions :=
  notin_M_update_r (notin_M1_r h0 h1) h2

/-- 1. D-LetRegion: `R2` becomes the fresh runtime region `F2 ↦ Nat`. -/
theorem step1 : Nonempty (Step decls [fd] Θf [] M0 main Θ1 [] M0 e1) :=
  step_eq (Step.ctx .hole _ _ _ main _ _ _ _
    (BStep.letRegion Θf [] M0 rR2 tNat _ rF2
      ⟨by simp [Store.regions], notin_initM_r (by decide), by decide, by decide,
        by simp [Θf, Θb, b, rR, rR0, rF2]⟩ (by open_region))) rfl rfl (by esimp)

/-- 2. D-LetLoc-Start: `L5` becomes the fresh `F5`. -/
theorem step2 : Nonempty (Step decls [fd] Θ1 [] M0 e1 Θ1 [] M1 e2) :=
  step_eq (Step.ctx .hole _ _ _ e1 _ _ _ _
    (BStep.letLocStart Θ1 [] M0 aL5 rF2 tNat _ aF5 c0 Θ1_F2 (hzero _)
      ⟨notin_initM_a (by decide), by decide, by decide⟩ (by open_atom))) rfl rfl (by esimp)

/-- 3. D-App, the first call `f [F5^{F2}] []`, under `let q`: Freshen renames
`R3, L7, p` to `Ga, Ga, ga`; `σ` sends `L0^R0 ↦ F5^{F2}`. -/
theorem step3 : Nonempty (Step decls [fd] Θ1 [] M1 e2 Θ1 [] M1 e3) :=
  step_eq (Step.ctx (.letC vq tq .hole call2) _ _ _ (.app vf [l5] []) _ _ _ _
    (BStep.app Θ1 [] M1 vf [l5] [] sch0 [] body _ _ _ (hfun _ rfl) hshape0 rfl rfl (hcons0 _)
      ⟨List.nodup_singleton _, List.nodup_singleton _, List.nodup_singleton _,
        by intro a ha; simp at ha; subst ha
           exact ⟨notin_M1_a (by decide) (by decide), by decide, by decide⟩,
        by intro r hr; simp at hr; subst hr
           exact ⟨by simp [Store.regions], notin_M1_r (by decide) (by decide), by decide, by decide,
             by simp [Θ1, Θf, Θb, b, rR, rR0, rGa, rF2]⟩,
        by intro x hx; simp at hx; subst hx; exact ⟨by decide, by decide⟩⟩
      (freshen_body aGa rGa vga) (by decide) (by decide) (by decide)))
    rfl rfl (by rw [inst_body _ _ _ _ (by decide)]; rfl)

/-- 4. D-LetRegion in the first callee: `Ga` becomes the fresh runtime region `Fa ↦ U`. -/
theorem step4 : Nonempty (Step decls [fd] Θ1 [] M1 e3 Θ2 [] M1 e4) :=
  step_eq (Step.ctx (.letC vq tq .hole call2) _ _ _ (bodyAt rGa aGa vga l5) _ _ _ _
    (BStep.letRegion Θ1 [] M1 rGa tU _ rFa
      ⟨by simp [Store.regions], notin_M1_r (by decide) (by decide), by decide, by decide,
        by simp [Θ1, Θf, Θb, b, rR, rR0, rF2, rFa]⟩ (by open_region))) rfl rfl (by esimp)

/-- 5. D-LetLoc-Start: `Ga` (the atom) becomes the fresh `aFa`. -/
theorem step5 : Nonempty (Step decls [fd] Θ2 [] M1 e4 Θ2 [] M2 e5) :=
  step_eq (Step.ctx (.letC vq tq .hole call2) _ _ _ ba4 _ _ _ _
    (BStep.letLocStart Θ2 [] M1 aGa rFa tU _ aFa c0 Θ2_Fa (hzero _)
      ⟨notin_M1_a (by decide) (by decide), by decide, by decide⟩ (by open_atom))) rfl rfl (by esimp)

/-- 6. D-DataConstructor: `MkU` at `aFa^{Fa}`, cell `Fa.ε[0]`. -/
theorem step6 : Nonempty (Step decls [fd] Θ2 [] M2 e5 Θ2 S1 M2 e6) :=
  step_eq (Step.ctx (.letC vq tq (.letC vga ⟨tU, Loc.root aFa rFa⟩ .hole (.datacon kZ l5 [])) call2)
    _ _ _ (.datacon kMkU (Loc.root aFa rFa) []) _ _ _ _
    (BStep.dataCon Θ2 [] M2 kMkU (Loc.root aFa rFa) [] 0 (fun _ => none)
      (mres Θ2_Fa (by msimp)))) rfl rfl rfl

/-- 7. D-Let-Val for `ga` (unused). -/
theorem step7 : Nonempty (Step decls [fd] Θ2 S1 M2 e6 Θ2 S1 M2 e7) :=
  step_eq (Step.ctx (.letC vq tq .hole call2) _ _ _ ba6 _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide)))
    rfl rfl (by esimp)

/-- 8. D-DataConstructor: the first call's result `Z` at `F5^{F2}`, cell `F2.ε[0]`,
in the caller's local region. -/
theorem step8 : Nonempty (Step decls [fd] Θ2 S1 M2 e7 Θ2 S2 M2 e8) :=
  step_eq (Step.ctx (.letC vq tq .hole call2) _ _ _ (.datacon kZ l5 []) _ _ _ _
    (BStep.dataCon Θ2 S1 M2 kZ l5 [] 0 (fun _ => none) (mres Θ2_F2 (by msimp)))) rfl rfl rfl

/-- 9. D-Let-Val for `q`. -/
theorem step9 : Nonempty (Step decls [fd] Θ2 S2 M2 e8 Θ2 S2 M2 call2) :=
  step_eq (Step.ctx .hole _ _ _ e8 _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))) rfl rfl (by esimp)

/-- 10. D-App, the second call `f [L^R] []`: Freshen renames `R3, L7, p` to
`Gb, Gb, gb`, fresh also for the `Θ`, `S` and `M` the first call left. -/
theorem step10 : Nonempty (Step decls [fd] Θ2 S2 M2 call2 Θ2 S2 M2 e10) :=
  step_eq (Step.ctx .hole _ _ _ call2 _ _ _ _
    (BStep.app Θ2 S2 M2 vf [Loc.root aL rR] [] sch0 [] body _ _ _ (hfun _ rfl) hshape0 rfl rfl
      (hcons0 _)
      ⟨List.nodup_singleton _, List.nodup_singleton _, List.nodup_singleton _,
        by intro a ha; simp at ha; subst ha
           exact ⟨notin_M2_a (by decide) (by decide) (by decide), by decide, by decide⟩,
        by intro r hr; simp at hr; subst hr
           exact ⟨by simp [Store.regions, S2, ρa, ρ2, rFa, rF2, rGb],
             notin_M2_r (by decide) (by decide) (by decide), by decide, by decide,
             by simp [Θ2, Θ1, Θf, Θb, b, rR, rR0, rGb, rF2, rFa]⟩,
        by intro x hx; simp at hx; subst hx; exact ⟨by decide, by decide⟩⟩
      (freshen_body aGb rGb vgb) (by decide) (by decide) (by decide)))
    rfl rfl (inst_body _ _ _ _ (by decide))

/-- 11. D-LetRegion in the second callee: `Gb` becomes the fresh runtime region
`Fb ↦ U`, distinct from `Fa` (`Θ2(Fb) = none` while `Θ2(Fa) = U`). -/
theorem step11 : Nonempty (Step decls [fd] Θ2 S2 M2 e10 ΘF S2 M2 e11) :=
  step_eq (Step.ctx .hole _ _ _ e10 _ _ _ _
    (BStep.letRegion Θ2 S2 M2 rGb tU _ rFb
      ⟨by simp [Store.regions, S2, ρa, ρ2, rFa, rF2, rFb],
        notin_M2_r (by decide) (by decide) (by decide), by decide, by decide,
        by simp [Θ2, Θ1, Θf, Θb, b, rR, rR0, rF2, rFa, rFb]⟩ (by open_region))) rfl rfl (by esimp)

/-- 12. D-LetLoc-Start: `Gb` (the atom) becomes the fresh `aFb`. -/
theorem step12 : Nonempty (Step decls [fd] ΘF S2 M2 e11 ΘF S2 MF e12) :=
  step_eq (Step.ctx .hole _ _ _ e11 _ _ _ _
    (BStep.letLocStart ΘF S2 M2 aGb rFb tU _ aFb c0 ΘF_Fb (hzero _)
      ⟨notin_M2_a (by decide) (by decide) (by decide), by decide, by decide⟩ (by open_atom))) rfl rfl (by esimp)

/-- 13. D-DataConstructor: `MkU` at `Ab^{Fb}`, cell `Fb.ε[0]`. -/
theorem step13 : Nonempty (Step decls [fd] ΘF S2 MF e12 ΘF S3 MF e13) :=
  step_eq (Step.ctx (.letC vgb ⟨tU, Loc.root aFb rFb⟩ .hole e14) _ _ _
    (.datacon kMkU (Loc.root aFb rFb) []) _ _ _ _
    (BStep.dataCon ΘF S2 MF kMkU (Loc.root aFb rFb) [] 0 (fun _ => none)
      (mres ΘF_Fb (by msimp)))) rfl rfl rfl

/-- 14. D-Let-Val for `gb` (unused). -/
theorem step14 : Nonempty (Step decls [fd] ΘF S3 MF e13 ΘF S3 MF e14) :=
  step_eq (Step.ctx .hole _ _ _ e13 _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))) rfl rfl (by esimp)

/-- 15. D-DataConstructor: `Z` at `L^R`, cell `R.ε[0]`. -/
theorem step15 : Nonempty (Step decls [fd] ΘF S3 MF e14 ΘF SFin MF vFin) :=
  step_eq (Step.ctx .hole _ _ _ e14 _ _ _ _
    (BStep.dataCon ΘF S3 MF kZ (Loc.root aL rR) [] 0 (fun _ => none)
      (mres ΘF_R (by msimp)))) rfl rfl rfl

/-- The run, in exactly 15 steps: the step lemmas above, counted. -/
theorem run_steps : SoCal.Exec.NSteps P.decls P.funs 15 (programTheta P b) [] (initM b c0) P.main
    ΘF SFin MF vFin := by
  rw [show programTheta P b = Θf from theta_eq main]
  exact .succ step1 <| .succ step2 <| .succ step3 <| .succ step4 <| .succ step5 <|
    .succ step6 <| .succ step7 <| .succ step8 <| .succ step9 <| .succ step10 <|
    .succ step11 <| .succ step12 <| .succ step13 <| .succ step14 <| .succ step15 <|
    .zero _ _ _ _

/-- The run from `⟨Θ_{P;b}; ε; {L^R ↦ c₀}; e₀⟩` to `locval(L^R)`: fifteen steps. -/
theorem run : MultiStep P.decls P.funs (programTheta P b) [] (initM b c0) P.main
    ΘF SFin MF vFin :=
  run_steps.multi

/-- The final store: the first callee's `MkU` in `Fa`, the first call's result `Z`
in the caller's region `F2`, the second callee's `MkU` in `Fb`, and the result `Z`
at `R.ε[0]`. -/
theorem final_store : SFin = [(⟨⟨rFa, []⟩, 0⟩, kMkU), (⟨⟨rF2, []⟩, 0⟩, kZ),
    (⟨⟨rFb, []⟩, 0⟩, kMkU), (⟨⟨rR, []⟩, 0⟩, kZ)] := rfl

/-- The final `Θ` is `Θ_{P;b}[F2 ↦ Nat][Fa ↦ U][Fb ↦ U]`. -/
theorem final_theta : ΘF = Function.update (Function.update (Function.update (programTheta P b)
    rF2 (some tNat)) rFa (some tU)) rFb (some tU) := by
  rw [show programTheta P b = Θf from theta_eq main]; rfl

/-- The two calls allocate distinct runtime regions: `Fa` (the first call's
D-LetRegion, step 4) and `Fb` (the second's, step 11) are distinct, neither is
in `dom Θ_{P;b}`, `Fb` was not in the `Θ` of its allocation (which already held
`Fa`), and both are keys of the final `Θ`, at `U`. -/
theorem two_calls_distinct_regions : rFa ≠ rFb ∧
    programTheta P b rFa = none ∧ programTheta P b rFb = none ∧ Θ2 rFb = none ∧
    ΘF rFa = some tU ∧ ΘF rFb = some tU := by
  rw [show programTheta P b = Θf from theta_eq main]
  refine ⟨by decide, by simp [Θf, Θb, b, rR, rR0, rFa], by simp [Θf, Θb, b, rR, rR0, rFb],
    by simp [Θ2, Θ1, Θf, Θb, b, rR, rR0, rF2, rFa, rFb], by simp [ΘF, Θ2, rFa, rFb], ΘF_Fb⟩

def vwfResult : VWF decls SFin ρR c0 tNat (cN 1) := vwfNullary SFin ρR 0 tNat kZ inC_Z ⟨3, rfl⟩
def vwfFirst : VWF decls SFin ρ2 c0 tNat (cN 1) := vwfNullary SFin ρ2 0 tNat kZ inC_Z ⟨1, rfl⟩

/-- The result reads `Z` at `R.ε[0]`; the first call's result reads `Z` at `F2.ε[0]`. -/
theorem result_reads : vwfResult.reads = {⟨ρR, 0⟩} ∧ Holds SFin ρR 0 kZ ∧
    vwfFirst.reads = {⟨ρ2, 0⟩} ∧ Holds SFin ρ2 0 kZ :=
  ⟨by simp [vwfResult, vwfNullary, VWF.reads], ⟨3, rfl⟩,
    by simp [vwfFirst, vwfNullary, VWF.reads], ⟨1, rfl⟩⟩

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

Each theorem below states one claim of `mechanization/examples/programs/L22.claims.json` in the
shape `SoCal.Examples.Claim` gives its kind; `SoCal.Examples.Programs.Claims` (generated) checks it
against the claims file. Admission is `admitted` itself. -/

section claims

open SoCal.Exec

/-- Claim `L22.execution`: the run `run_steps` reaches `locval(L^R)` in exactly 15 steps; its final
store `SFin` (`final_store`) has 4 events in all, writes no address twice, has these events at `R`
(the bootstrap region; the others are in the regions the run allocated), and reads `Z` from `R.ε`
(`vwfResult`): one final configuration. -/
theorem claim_execution : Claim.ExecStepsStore P b 15 4
    [(⟨⟨rR, []⟩, 0⟩, kZ)]
    (.node kZ []) :=
  ⟨c0, hzero _, _, _, _, run_steps, rfl, rfl, by decide, _, vwfResult, rfl⟩

/-- Claim `L22.type-safety`: `thm_type_safety` from the initial configuration. -/
theorem claim_type_safety : Claim.TypeSafety P b := Claim.TypeSafety.of_admitted admitted (hzero _)

end claims

end SoCal.Examples.Legal.L22
