/-
I26 (illegal: `¬ Typable` at every bootstrap, by T-Program's no-location-value
premise): a runtime location value `locval(L^R)` written in the source.

Purpose. `locval(L^ρ)` is a runtime value: D-DataConstructor and D-Let-Val
produce it. T-Program asks that no location value occur in `fd⃗` or in the main
expression (premise `hnoloc`). Here the main expression writes `MkU` at `L^R`
and then returns `locval(L^R)` instead of the let-bound variable. Everything
else about the program is fine: its datatype declarations are well formed, the
bootstrap region is typed `U`, and the main expression HAS a typing derivation
at T-Program's bootstrap components (T-Concrete-Loc types `locval(L^R)`
because T-Let has put `L^R` into `Σ`), discharged as T-Program asks. So the
rejection is attributable to `hnoloc` alone (`other_premises`). Replacing
`locval(L^R)` by `x` gives a legal program (not proved here).

Listing: generated on its page from `mechanization/examples/programs/I26.program.json` (types `U` = `tU`; constructor `MkU` = `kMkU`; variable `x` = `vx`;
atom `L` = `aL`; region `R` = `rR`). The program data are generated into `SoCal.Examples.Programs.I26`.

Classification: illegal, `∀ b, ¬ Typable P b`, by T-Program's premise that no
location value occurs in the main expression (`ProgType.tProg`'s `hnoloc`,
second conjunct). `other_premises` proves every other T-Program premise at
`b`: `⊢data`, `Θ_{P;b}(R) = U`, and the main typing with its discharge and
root-claim conditions (there are no functions, so the function premises hold
vacuously).
-/
import SoCal.Examples.Common
import SoCal.Examples.Programs.I26

namespace SoCal.Examples.Illegal.I26

open SoCal SoCal.Examples

def ρ0 : Pos := ⟨rR, []⟩

@[simp] theorem P_decls : P.decls = decls := rfl
@[simp] theorem P_funs : P.funs = [] := rfl
@[simp] theorem P_main : P.main = main := rfl
@[simp] theorem b_R : b.R = rR := rfl
@[simp] theorem b_L : b.L = aL := rfl

theorem main_locvals : P.main.locvals = [Loc.root aL rR] := by
  simp [main, Expr.locvals, Val.locvals]

/-- No T-Program derivation exists at any bootstrap data. -/
theorem rejected : ∀ b : Boot, ¬ Typable P b := fun _ h => by
  have := h.noLocvals.2
  rw [main_locvals] at this
  exact List.cons_ne_nil _ _ this

/-! ### Every other T-Program premise holds -/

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

attribute [local simp] regPath_iff typeAt_iff pathOf_iff theta_iff hΘ

local macro "wsimp" : tactic => `(tactic| simp [ρ0, Loc.root, rootFamily, bootA, constFam,
  famDescUpdate, AEnv.set, Function.update_apply, InFieldLinks, LocExpr.IsAdvField, aL, rR,
  Loc.mk.injEq, Pos.mk.injEq, AObs])

/-- Every premise of T-Program except `hnoloc`: `⊢data dd⃗`, the (vacuous)
function premises, `Θ_{P;b}(R) = U`, and a main typing at the bootstrap
components with its discharge and root-claim conditions. -/
theorem other_premises :
    WfDecl P.decls ∧ (P.funs.map (·.name)).Nodup ∧ (∀ fd ∈ P.funs, fd.body.locvals = []) ∧
    programTheta P b b.R = some tU ∧
    ∃ A' N' U', Nonempty (HasType P.decls P.funs (programTheta P b)
        (bootJudg P.decls (programTheta P b) b.R b.L A' N' U' P.main ⟨tU, Loc.root aL rR⟩ tU)) ∧
      rootFamily P.decls (programTheta P b) b.L b.R ∩ N' = ∅ ∧ (∀ l ∈ U', l.pos.path = []) := by
  refine ⟨wfDecl, List.nodup_nil, by simp, hΘ, _, _, _,
    ⟨HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vx tU (Loc.root aL rR) _ _ _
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
      (HasType.tLoc _ _ _ _ _ _ tU tU (Loc.root aL rR) (by simp) hΘ (.nil _))⟩,
    ?_, ?_⟩
  · ext ⟨a, r, p⟩; wsimp
  · wsimp

end SoCal.Examples.Illegal.I26
