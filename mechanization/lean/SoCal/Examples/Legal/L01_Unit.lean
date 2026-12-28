/-
L01 (legal source program): the smallest legal program.

Purpose. One nullary datatype, no functions, and a main expression that writes
the one constructor at the bootstrap location. It exercises T-Program,
T-DataConstructor at `p = 0` (no fields, so the entry check reads
`A(R) = L` and `L^R ∈ N`), and one D-DataConstructor step.

Listing: generated from `mechanization/examples/programs/L01.program.json` on
`mechanization/examples/legal/L01-unit.md` (atoms `L` = `aL`; region `R` = `rR`). The program data (`decls`, `main`, `P`, `b`
and the symbols) is generated into `SoCal.Examples.Programs.L01`.

Classification: legal source program. Proved: `Admitted P b`; a one-step run
to `locval(L^R)` with final store `[(R.ε[0], MkU)]`; the traversal of `U` from
the zero cursor reads `MkU` at `R.ε[0]` back; `thm_type_safety` at the initial
and final configurations.
-/
import SoCal.Examples.CommonSafety
import SoCal.Examples.ClaimShapes
import SoCal.Examples.Programs.L01

namespace SoCal.Examples.Legal.L01

open SoCal SoCal.Examples

def ρ0 : Pos := ⟨rR, []⟩

/-- The zero cursor of `U`. -/
def c0 : Cursor := .mk 0 fun _ => none

@[simp] theorem P_decls : P.decls = decls := rfl
@[simp] theorem P_funs : P.funs = [] := rfl
@[simp] theorem P_main : P.main = main := rfl
@[simp] theorem b_R : b.R = rR := rfl
@[simp] theorem b_L : b.L = aL := rfl
@[simp] theorem b_τ : b.τ = tU := rfl

/-! ### Datatype facts -/

theorem inCtors_iff (τ : Ty) (K : Con) (τs : List Ty) :
    InCtors decls τ K τs ↔ τ = tU ∧ K = kMkU ∧ τs = [] := by
  simp [InCtors, decls, eq_comm, and_comm, and_left_comm]

theorem not_inFac (κ : Key) : ¬ InFac decls tU κ := by
  rintro ⟨τs, τj, hK, -, hj, -⟩
  rw [inCtors_iff] at hK
  obtain ⟨-, -, rfl⟩ := hK
  simp at hj

theorem pathOf_iff (π : Path) : PathOf decls tU π ↔ π = [] := by
  constructor
  · rintro (_ | ⟨_, _, _, _, h, _, _⟩)
    · rfl
    · exact absurd h (not_inFac _)
  · rintro rfl; exact .nil _

theorem typeAt_iff {π : Path} {τ : Ty} : TypeAt decls tU π τ ↔ π = [] ∧ τ = tU := by
  constructor
  · rintro (_ | ⟨_, _, _, _, _, h, _, _⟩)
    · exact ⟨rfl, rfl⟩
    · exact absurd h (not_inFac _)
  · rintro ⟨rfl, rfl⟩; exact .nil _

theorem wfDecl : WfDecl decls where
  names_unique := by decide
  complete := by
    intro d hd K τs hK τ' hτ'
    simp [decls] at hd; subst hd
    simp at hK; obtain ⟨-, rfl⟩ := hK; simp at hτ'
  ordered := by
    intro d hd K τs hK
    simp [decls] at hd; subst hd
    simp at hK; obtain ⟨-, rfl⟩ := hK
    exact ⟨0, le_rfl, fun j hj => absurd hj (Nat.not_lt_zero _), fun j _ h => absurd h (by simp)⟩
  acyclic := by
    intro τ h
    have : ∀ a c, Packs decls a c → False := by
      rintro a c ⟨K, τs, hK, hc, -⟩
      rw [inCtors_iff] at hK
      obtain ⟨-, -, rfl⟩ := hK
      simp at hc
    cases h with
    | single h => exact this _ _ h
    | tail _ h => exact this _ _ h
  inhabited := by
    intro d hd; simp [decls] at hd; subst hd; simp

theorem inC_MkU : InCtors decls tU kMkU [] := (inCtors_iff _ _ _).2 ⟨rfl, rfl, rfl⟩

@[simp] theorem nf_MkU : numFactored [] tU = 0 := rfl

/-! ### The source hypotheses -/

theorem hcons : ConsistentAnnotations P b := by
  intro R τ₁ τ₂ h₁ h₂
  simp [BRel, P, main, b, Expr.letregions] at h₁ h₂
  rw [h₁.2, h₂.2]

theorem hdecl : DeclaredAnnotations P b := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [P, main, Expr.letregions]
  · simp [P, main, Expr.starts]
  · simp [P]
  · exact ⟨_, List.mem_singleton_self _, rfl⟩

theorem hsb : SinglyBound P.main P.funs b.L b.R := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro ab hab; simp [P, main, Expr.atomBinders] at hab
  · intro rb hrb; simp [P, main, Expr.regionBinders] at hrb
  · intro i hi; simp [P] at hi

theorem hΘ : programTheta P b rR = some tU := programTheta_boot hcons

theorem theta_iff {R : Region} {τ : Ty} : programTheta P b R = some τ ↔ R = rR ∧ τ = tU := by
  constructor
  · intro h
    have := brel_of_programTheta h
    simpa [BRel, P, main, b, Expr.letregions] using this
  · rintro ⟨rfl, rfl⟩; exact hΘ

theorem regPath_iff {R : Region} {π : Path} :
    RegPath decls (programTheta P b) R π ↔ R = rR ∧ π = [] := by
  simp [RegPath, theta_iff, pathOf_iff]

theorem hzero : IsZeroCursor P.decls b.τ c0 :=
  .mk _ _ (fun _ => tU) (fun κ => by simpa using not_inFac κ : ∀ κ, _ ↔ InFac decls tU κ)
    (by simp) (by simp)

attribute [local simp] regPath_iff typeAt_iff pathOf_iff theta_iff hΘ

local macro "wsimp" : tactic => `(tactic| simp [ρ0, Loc.root, rootFamily, bootA, constFam,
  famDescUpdate, AEnv.set, Function.update_apply, InFieldLinks, LocExpr.IsAdvField, aL, rR,
  Loc.mk.injEq, Pos.mk.injEq, AObs])

/-! ### The T-Program derivation -/

theorem hprog : ∃ A' N' U', Nonempty
    (ProgType (programTheta P b) P b.R b.L A' N' U' ⟨tU, Loc.root aL rR⟩) := by
  refine ⟨_, _, _, ⟨ProgType.tProg _ _ _ _ tU wfDecl (fun i => absurd i.2 (by simp))
    List.nodup_nil ⟨by simp, by simp [main, Expr.locvals]⟩ hΘ
    (HasType.tData _ _ _ _ _ _ kMkU aL ρ0 [] tU tU [] (fun _ => aL) (fun _ => aL)
      (constFam P.decls (programTheta P b) rR aL)
      inC_MkU hΘ (.nil _) rfl rfl
      (fun j h1 h2 => absurd h2 (by simp; omega))
      (fun h => absurd h (by simp))
      (fun k h1 h2 => absurd h2 (by simp; omega))
      (by wsimp) (by wsimp)
      (fun j h1 h2 => absurd h2 (by simp; omega))
      (fun π' h hne => absurd ((pathOf_iff _).1 h) hne)
      ⟨fun h => absurd h (by simp), fun _ => ⟨by wsimp, by wsimp⟩⟩
      (fun j h1 h2 => absurd h2 (by simp; omega))
      (fun t ht => absurd ht (by simp))
      (by wsimp)
      (fun j => absurd j.2 (by simp))
      (fun t => absurd t.2 (by simp)))
    ?hdisch ?hroot⟩⟩
  case hdisch => ext ⟨a, r, p⟩; wsimp
  case hroot => wsimp

theorem typable : Typable P b := by
  obtain ⟨A', N', U', h⟩ := hprog
  exact ⟨A', N', U', _, h⟩

theorem admitted : Admitted P b := ⟨hcons, hdecl, hsb, typable⟩

/-! ### The run: one D-DataConstructor step -/

/-- The initial location map `{L^R ↦ c₀}`. -/
def M0 : MEnv := initM b c0

def SFin : Store := [(⟨ρ0, 0⟩, kMkU)]
def eFin : Expr := .val (.locval (Loc.root aL rR))

/-- The run, in exactly 1 step. -/
theorem run_steps : SoCal.Exec.NSteps P.decls P.funs 1 (programTheta P b) [] (initM b c0) P.main
    (programTheta P b) SFin M0 eFin :=
  .succ ⟨Step.ctx .hole _ _ _ main _ _ _ _
      (BStep.dataCon (programTheta P b) [] M0 kMkU (Loc.root aL rR) [] 0 (fun _ => none)
        ⟨[], [], tU, tU, c0, by simp [M0, initM, Loc.root], rfl, hΘ, .nil _, .nil _, rfl⟩)⟩
    (.zero _ _ _ _)

theorem run : MultiStep P.decls P.funs (programTheta P b) [] (initM b c0) P.main
    (programTheta P b) SFin M0 eFin :=
  run_steps.multi

/-- The final store: one event, `MkU` at `R.ε[0]`. -/
theorem final_store : SFin = [(⟨⟨rR, []⟩, 0⟩, kMkU)] := rfl

theorem isCursor0 : IsCursor decls tU c0 :=
  .mk _ _ _ (fun _ => tU) (fun κ => by simpa using not_inFac κ) (by simp) (by simp)

/-- The traversal of `U` from the zero cursor at `R.ε`, over the final store:
it reads the tag at `R.ε[0]` and ends at `⟨1⟩`. -/
def vwfResult : VWF decls SFin ρ0 c0 tU (.mk 1 fun _ => none) :=
  VWF.data ρ0 0 (fun _ => none) tU kMkU [] 0 0 (fun _ => c0)
    (fun j => j.elim0) (fun j => j.elim0) (fun _ => .mk 1 fun _ => none) isCursor0 ⟨0, rfl⟩
    inC_MkU rfl rfl rfl (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) rfl
    (fun k => k.elim0)

theorem result_reads : Nonempty (VWF decls SFin ρ0 c0 tU (.mk 1 fun _ => none)) := ⟨vwfResult⟩

/-- The traversal reads exactly the cell `R.ε[0]`, which holds `MkU`. -/
theorem result_tags : vwfResult.reads = {⟨ρ0, 0⟩} ∧ Holds SFin ρ0 0 kMkU := by
  refine ⟨?_, ⟨0, rfl⟩⟩
  simp [vwfResult, VWF.reads]

/-! ### Type safety, instantiated -/

theorem safe_initial : CfgWF P.decls P.funs (programTheta P b) b [] (initM b c0) P.main tU := by
  obtain ⟨A', N', U', ⟨Dp⟩⟩ := hprog
  exact (thm_type_safety hcons hdecl hsb Dp hzero (.refl _ _ _ _)).2.1

theorem safe_final : Theta.Ext (programTheta P b) (programTheta P b) ∧
    CfgWF P.decls P.funs (programTheta P b) b SFin M0 eFin tU ∧ eFin.IsVal := by
  obtain ⟨A', N', U', ⟨Dp⟩⟩ := hprog
  have h := thm_type_safety hcons hdecl hsb Dp hzero run
  exact ⟨h.1, h.2.1, trivial⟩

/-! ### The catalog's claims

Each theorem below states one claim of `mechanization/examples/programs/L01.claims.json` in the
shape `SoCal.Examples.Claim` gives its kind; `SoCal.Examples.Programs.Claims` (generated) checks it
against the claims file. Admission is `admitted` itself. -/

section claims

open SoCal.Exec

/-- Claim `L01.execution`: the run `run_steps` reaches `locval(L^R)` in exactly 1 step; its final
store `SFin` (`final_store`) has these events, all at `R`, writes no address twice, and reads `MkU`
(`vwfResult`): one final configuration. -/
theorem claim_execution : Claim.ExecStepsStore P b 1 1
    [(⟨⟨rR, []⟩, 0⟩, kMkU)]
    (.node kMkU []) :=
  ⟨c0, hzero, _, _, _, run_steps, rfl, rfl, by decide, _, vwfResult, rfl⟩

/-- Claim `L01.type-safety`: `thm_type_safety` from the initial configuration (`safe_initial`
and `safe_final` are its instances at the first and last configurations of `run`). -/
theorem claim_type_safety : Claim.TypeSafety P b := Claim.TypeSafety.of_admitted admitted hzero

end claims

end SoCal.Examples.Legal.L01
