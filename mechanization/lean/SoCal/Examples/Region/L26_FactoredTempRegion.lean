/-
L26 (legal source program, region-allocation extension): a factored field
in a temporary region.

Purpose. A temporary region `R3 : Box` holds a `Box` whose field `P` is
factored: `start` makes both `L7^{R3}` and the field location
`L7^{R3.(MkBox,1)}` pending; `MkP` moves the field location from `N` to `U`;
`MkBox` consumes it and adds the root `L7^{R3}`. So the only consumable
location left at `R3` is a root (T-LetRegion's roots premise), and masking
removes it: the `letregion`'s conclusion has `U = {L^R}` (`masked`). The Box
typing follows L05.

Listing: generated from `mechanization/examples/programs/L26.program.json` on its page (atoms `L, L7, L8` = `aL, aL7, aL8`; regions `R, R3` = `rR, rR3`; variables `p, bx` = `vp, vy`).
The program data is generated into `SoCal.Examples.Programs.L26`, with the symbols of
`Region.Common` used by name.

Classification: legal source program. Proved: `admitted : Admitted P b`; the
body's consumable output at `R3` is the root `L7^{R3}` for every derivation of
the body (`body_output_at_R3`); an eight-step run from `⟨Θ_{P;b}; ε; {L^R ↦ c₀}; e₀⟩`
(`Θ_{P;b} = {R ↦ U}`) to `locval(L^R)`: D-LetRegion allocates `F3 ↦ Box`,
D-LetLoc-Start binds `F7^{F3}` at the zero cursor of `Box`
(`⟨0⟩ (MkBox,1) ↦ ⟨0⟩`), D-LetLoc-Advance-Field traverses the written `MkP`;
final `Θ = {R ↦ U, F3 ↦ Box}` (`final_theta`); final store
`[(F3.(MkBox,1)[0], MkP), (F3.ε[0], MkBox), (R.ε[0], MkU)]` (`final_store`);
the traversal of `U` at `R.ε` reads `MkU`, and the traversal of `Box` at
`F3.ε` reads `MkBox` and its field's `MkP` (`result_reads`, `local_reads`).

Type safety (`thm_type_safety`, through `TypableAt.initial` and
`TypableAt.final` of `Region.Common`, from `admitted`, the typing at the result
type `typableAt` and the zero cursor): `safe_initial`, the initial
configuration is well formed; `safe_final`, the configuration `run` reaches
extends `Θ_{P;b}`, is well formed, and is a value, hence final.
-/
import SoCal.Examples.Region.Common
import SoCal.Examples.ClaimShapes
import SoCal.Examples.Programs.L26

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SoCal.Examples.Legal.L26

open SoCal SoCal.Examples.Region

/-! ### Datatypes and typing -/

def kB1 : Key := ⟨kMkBox, 1⟩


theorem inCtors_iff (τ : Ty) (K : Con) (τs : List Ty) :
    InCtors decls τ K τs ↔ (τ = tU ∧ K = kMkU ∧ τs = []) ∨ (τ = tP ∧ K = kMkP ∧ τs = []) ∨
      (τ = tBox ∧ K = kMkBox ∧ τs = [tP]) ∨ (τ = tBox ∧ K = kNil ∧ τs = []) := by
  simp only [InCtors, decls, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h | h⟩) <;> simp_all
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> simp [tU, tP, tBox]

theorem inC_MkU : InCtors decls tU kMkU [] := (inCtors_iff _ _ _).2 (.inl ⟨rfl, rfl, rfl⟩)
theorem inC_MkP : InCtors decls tP kMkP [] := (inCtors_iff _ _ _).2 (.inr (.inl ⟨rfl, rfl, rfl⟩))
theorem inC_MkBox : InCtors decls tBox kMkBox [tP] :=
  (inCtors_iff _ _ _).2 (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))
theorem inC_Nil : InCtors decls tBox kNil [] :=
  (inCtors_iff _ _ _).2 (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩)))

theorem inFac_iff (τ : Ty) (κ : Key) : InFac decls τ κ ↔ τ = tBox ∧ κ = kB1 := by
  constructor
  · rintro ⟨τs, τj, hK, h1, hj, hne⟩
    rw [inCtors_iff] at hK
    rcases hK with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨rfl, hK, rfl⟩ | ⟨-, -, rfl⟩
    · simp at hj
    · simp at hj
    · refine ⟨rfl, ?_⟩
      rcases κ with ⟨K, j⟩
      simp only at hK h1 hj; subst hK
      rcases j with _ | _ | j
      · omega
      · rfl
      · simp at hj
    · simp at hj
  · rintro ⟨rfl, rfl⟩
    exact ⟨[tP], tP, inC_MkBox, le_rfl, rfl, by decide⟩

theorem typeOfField_iff (K : Con) (j : ℕ) (τ' : Ty) :
    TypeOfField decls K j τ' ↔ K = kMkBox ∧ j = 1 ∧ τ' = tP := by
  constructor
  · rintro ⟨τ, τs, hK, -, h1, hj⟩
    rw [inCtors_iff] at hK
    rcases hK with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨-, -, rfl⟩
    · simp at hj
    · simp at hj
    · rcases j with _ | _ | j
      · omega
      · simp at hj; exact ⟨rfl, rfl, hj.symm⟩
      · simp at hj
    · simp at hj
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨tBox, [tP], inC_MkBox, ?_, le_rfl, rfl⟩
    intro τ₂ τs₂ h
    rw [inCtors_iff] at h
    rcases h with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨rfl, -, rfl⟩ | ⟨-, h, -⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact ⟨rfl, rfl⟩
    · exact absurd h (by decide)

theorem tof_B1 : TypeOfField decls kMkBox 1 tP := (typeOfField_iff _ _ _).2 ⟨rfl, rfl, rfl⟩

theorem pathOf_leaf {τ : Ty} (h : τ ≠ tBox) (π : Path) : PathOf decls τ π ↔ π = [] := by
  constructor
  · rintro (_ | ⟨_, _, _, _, h', _, _⟩)
    · rfl
    · exact absurd ((inFac_iff _ _).1 h').1 h
  · rintro rfl; exact .nil _

theorem pathOf_iff (τ : Ty) (π : Path) : PathOf decls τ π ↔ π = [] ∨ (τ = tBox ∧ π = [kB1]) := by
  constructor
  · rintro (_ | ⟨_, τj, κ, π, h, hty, hp⟩)
    · exact .inl rfl
    · obtain ⟨rfl, rfl⟩ := (inFac_iff _ _).1 h
      obtain ⟨-, -, rfl⟩ := (typeOfField_iff _ _ _).1 hty
      obtain rfl := (pathOf_leaf (by decide) _).1 hp
      exact .inr ⟨rfl, rfl⟩
  · rintro (rfl | ⟨rfl, rfl⟩)
    · exact .nil _
    · exact .cons _ _ _ _ ((inFac_iff _ _).2 ⟨rfl, rfl⟩) tof_B1 (.nil _)

theorem typeAt_iff (τ : Ty) (π : Path) (τ' : Ty) :
    TypeAt decls τ π τ' ↔ (π = [] ∧ τ' = τ) ∨ (τ = tBox ∧ π = [kB1] ∧ τ' = tP) := by
  constructor
  · rintro (_ | ⟨_, τj, _, κ, π, h, hty, hp⟩)
    · exact .inl ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := (inFac_iff _ _).1 h
      obtain ⟨-, -, rfl⟩ := (typeOfField_iff _ _ _).1 hty
      rcases hp with _ | ⟨_, _, _, _, _, h', _, _⟩
      · exact .inr ⟨rfl, rfl, rfl⟩
      · exact absurd ((inFac_iff _ _).1 h').1 (by decide)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact .nil _
    · exact .cons _ _ _ _ _ ((inFac_iff _ _).2 ⟨rfl, rfl⟩) tof_B1 (.nil _)

theorem typeAt_B1 : TypeAt decls tBox [kB1] tP := (typeAt_iff _ _ _).2 (.inr ⟨rfl, rfl, rfl⟩)

theorem wfDecl : WfDecl decls where
  names_unique := by decide
  complete := by
    intro d hd K τs hK τ' hτ'
    simp [decls] at hd
    rcases hd with rfl | rfl | rfl
    · simp at hK; obtain ⟨-, rfl⟩ := hK; simp at hτ'
    · simp at hK; obtain ⟨-, rfl⟩ := hK; simp at hτ'
    · simp at hK
      rcases hK with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · simp at hτ'; subst hτ'; exact ⟨⟨tP, [(kMkP, [])]⟩, by simp [decls], rfl⟩
      · simp at hτ'
  ordered := by
    intro d hd K τs hK
    simp [decls] at hd
    rcases hd with rfl | rfl | rfl
    · simp at hK; obtain ⟨-, rfl⟩ := hK
      exact ⟨0, le_rfl, fun j hj => absurd hj (Nat.not_lt_zero _), fun j _ h => absurd h (by simp)⟩
    · simp at hK; obtain ⟨-, rfl⟩ := hK
      exact ⟨0, le_rfl, fun j hj => absurd hj (Nat.not_lt_zero _), fun j _ h => absurd h (by simp)⟩
    · simp at hK
      rcases hK with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · refine ⟨1, le_rfl, ?_, ?_⟩
        · intro j hj h; obtain rfl : j = 0 := by omega
          simp [tP, tBox]
        · intro j hj h; simp at h; omega
      · exact ⟨0, le_rfl, fun j hj => absurd hj (Nat.not_lt_zero _), fun j _ h => absurd h (by simp)⟩
  acyclic := by
    intro τ h
    have hP : ∀ a c, Packs decls a c → a = tBox ∧ c = tP := by
      rintro a c ⟨K, τs, hK, hc, -⟩
      rw [inCtors_iff] at hK
      rcases hK with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨rfl, -, rfl⟩ | ⟨-, -, rfl⟩
      · simp at hc
      · simp at hc
      · simp at hc; exact ⟨rfl, hc⟩
      · simp at hc
    have hP' : ∀ a c, Relation.TransGen (Packs decls) a c → c = tP := by
      intro a c h
      induction h with
      | single h => exact (hP _ _ h).2
      | tail _ h _ => exact (hP _ _ h).2
    have hP'' : ∀ a c, Relation.TransGen (Packs decls) a c → a = tBox := by
      intro a c h
      induction h with
      | single h => exact (hP _ _ h).1
      | tail _ _ ih => exact ih
    have h1 := hP' _ _ h
    have h2 := hP'' _ _ h
    rw [h1] at h2
    exact absurd h2 (by decide)
  inhabited := by
    intro d hd; simp [decls] at hd; rcases hd with rfl | rfl | rfl <;> simp

@[simp] theorem nf_nil (τ : Ty) : numFactored [] τ = 0 := rfl
@[simp] theorem nf_MkBox : numFactored [tP] tBox = 1 := by decide


/-! ### Names, regions, and the two region typing environments -/

def ρ3 : Pos := ⟨rR3, []⟩
/-- `L7^{R3}`, the root. -/
def l7 : Loc := ⟨aL7, ρ3⟩
/-- `L7^{R3.(MkBox,1)}`, the factored field location. -/
def lF : Loc := ⟨aL7, ρ3.child kB1⟩
/-- `L^R`, the bootstrap location. -/
def lR : Loc := Loc.root aL rR

/-- `Θ_{P;b} = {R ↦ U}`. -/
def ΘE : Theta := Function.update (fun _ => none) rR (some tU)
/-- `Θ_{P;b}[R3 ↦ Box]`, where the `letregion`'s body is read. -/
def ΘI : Theta := Function.update ΘE rR3 (some tBox)

theorem ΘE_iff {R : Region} {τ : Ty} : ΘE R = some τ ↔ R = rR ∧ τ = tU := by
  by_cases h : R = rR
  · subst h; simp [ΘE, eq_comm]
  · simp [ΘE, h]

theorem ΘI_iff {R : Region} {τ : Ty} :
    ΘI R = some τ ↔ (R = rR ∧ τ = tU) ∨ (R = rR3 ∧ τ = tBox) := by
  by_cases h : R = rR3
  · subst h; simp [ΘI, eq_comm, rR, rR3]
  · simp [ΘI, h, ΘE_iff]

@[simp] theorem ΘI_R3 : ΘI rR3 = some tBox := ΘI_iff.2 (.inr ⟨rfl, rfl⟩)
@[simp] theorem ΘI_R : ΘI rR = some tU := ΘI_iff.2 (.inl ⟨rfl, rfl⟩)
@[simp] theorem ΘE_R : ΘE rR = some tU := ΘE_iff.2 ⟨rfl, rfl⟩
@[simp] theorem ΘE_R3 : ΘE rR3 = none := by simp [ΘE, rR, rR3]

theorem regPathE_iff {R : Region} {π : Path} : RegPath decls ΘE R π ↔ R = rR ∧ π = [] := by
  simp only [RegPath, ΘE_iff]
  constructor
  · rintro ⟨τ, ⟨rfl, rfl⟩, h⟩
    exact ⟨rfl, (pathOf_leaf (by decide) _).1 h⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨tU, ⟨rfl, rfl⟩, .nil _⟩

theorem regPathI_iff {R : Region} {π : Path} :
    RegPath decls ΘI R π ↔ (R = rR ∧ π = []) ∨ (R = rR3 ∧ (π = [] ∨ π = [kB1])) := by
  simp only [RegPath, ΘI_iff]
  constructor
  · rintro ⟨τ, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h⟩
    · exact .inl ⟨rfl, (pathOf_leaf (by decide) _).1 h⟩
    · rcases (pathOf_iff _ _).1 h with h | ⟨-, h⟩
      · exact .inr ⟨rfl, .inl h⟩
      · exact .inr ⟨rfl, .inr h⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, h⟩)
    · exact ⟨tU, .inl ⟨rfl, rfl⟩, .nil _⟩
    · refine ⟨tBox, .inr ⟨rfl, rfl⟩, (pathOf_iff _ _).2 ?_⟩
      rcases h with rfl | rfl
      · exact .inl rfl
      · exact .inr ⟨rfl, rfl⟩

theorem inDescI_iff {R : Region} {π π' : Path} :
    InDesc decls ΘI R π π' ↔ (R = rR ∧ π = [] ∧ π' = []) ∨
      (R = rR3 ∧ ((π = [] ∧ (π' = [] ∨ π' = [kB1])) ∨ (π = [kB1] ∧ π' = [kB1]))) := by
  constructor
  · rintro ⟨τR, τp, πc, h1, h2, h3, rfl⟩
    rcases ΘI_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases (typeAt_iff _ _ _).1 h2 with ⟨rfl, rfl⟩ | ⟨h, -⟩
      · obtain rfl := (pathOf_leaf (by decide) _).1 h3; simp
      · exact absurd h (by decide)
    · rcases (typeAt_iff _ _ _).1 h2 with ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · rcases (pathOf_iff _ _).1 h3 with rfl | ⟨-, rfl⟩ <;> simp
      · obtain rfl := (pathOf_leaf (by decide) _).1 h3; simp
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩)⟩)
    · exact ⟨tU, tU, [], ΘI_R, .nil _, .nil _, rfl⟩
    · exact ⟨tBox, tBox, [], ΘI_R3, .nil _, .nil _, rfl⟩
    · exact ⟨tBox, tBox, [kB1], ΘI_R3, .nil _, (pathOf_iff _ _).2 (.inr ⟨rfl, rfl⟩), rfl⟩
    · exact ⟨tBox, tP, [], ΘI_R3, typeAt_B1, .nil _, rfl⟩

/-! ### Atoms of an allocation environment -/

/-- Every atom a family of `A` holds lies in `S`. -/
def AtomsIn (S : Set Atom) (A : AEnv) : Prop :=
  ∀ R F π a, A R = some (.started F) → F π = some a → a ∈ S

theorem AtomsIn.notin {S : Set Atom} {A : AEnv} {a : Atom} (h : AtomsIn S A) (ha : a ∉ S) :
    a ∉ A.atoms := fun ⟨R, F, π, hA, hF⟩ => ha (h R F π a hA hF)

theorem atomsIn_bootA {DD : Decls} {Θ : Theta} {R : Region} {L : Atom} :
    AtomsIn {L} (bootA DD Θ R L) := by
  intro R' F π a hA hF
  unfold bootA at hA; split_ifs at hA; cases hA
  unfold constFam at hF; split_ifs at hF; cases hF; rfl

theorem atomsIn_ins {S : Set Atom} {A : AEnv} {R : Region} (h : AtomsIn S A) :
    AtomsIn S (A.insertUnstarted R) := by
  intro R' F π a hA hF
  by_cases e : R' = R
  · subst e; simp [AEnv.insertUnstarted] at hA
  · rw [AEnv.insertUnstarted, Function.update_of_ne e] at hA; exact h _ _ _ _ hA hF

theorem atomsIn_start {DD : Decls} {Θ : Theta} {S : Set Atom} {A : AEnv} {R : Region} {L : Atom}
    (h : AtomsIn S A) (hL : L ∈ S) : AtomsIn S (A.start DD Θ R L) := by
  intro R' F π a hA hF
  by_cases e : R' = R
  · subst e; simp [AEnv.start] at hA; subst hA
    unfold constFam at hF; split_ifs at hF; cases hF; exact hL
  · rw [AEnv.start, Function.update_of_ne e] at hA; exact h _ _ _ _ hA hF

theorem atomsIn_fdu {DD : Decls} {Θ : Theta} {S : Set Atom} {A : AEnv} {R R₀ : Region}
    {F : Path → Option Atom} {π : Path} {L : Atom}
    (h : AtomsIn S A) (hF : A R = some (.started F)) (hL : L ∈ S) :
    AtomsIn S (A.set R (.started (famDescUpdate DD Θ F R₀ π L))) := by
  intro R' F' π' a hA hF'
  by_cases e : R' = R
  · subst e; simp [AEnv.set] at hA; subst hA
    unfold famDescUpdate at hF'; split_ifs at hF'
    · cases hF'; exact hL
    · exact h _ _ _ _ hF hF'
  · rw [AEnv.set, Function.update_of_ne e] at hA; exact h _ _ _ _ hA hF'

theorem atomsIn_upd {S : Set Atom} {A : AEnv} {R : Region}
    {F : Path → Option Atom} {π : Path} {L : Atom}
    (h : AtomsIn S A) (hF : A R = some (.started F)) (hL : L ∈ S) :
    AtomsIn S (A.set R (.started (famUpdate F π L))) := by
  intro R' F' π' a hA hF'
  by_cases e : R' = R
  · subst e; simp [AEnv.set] at hA; subst hA
    unfold famUpdate at hF'
    by_cases hπ : π' = π
    · subst hπ; simp at hF'; subst hF'; exact hL
    · rw [Function.update_of_ne hπ] at hF'; exact h _ _ _ _ hF hF'
  · rw [AEnv.set, Function.update_of_ne e] at hA; exact h _ _ _ _ hA hF'

theorem atomsIn_mono {S S' : Set Atom} {A : AEnv} (h : AtomsIn S A) (hS : S ⊆ S') :
    AtomsIn S' A := fun R F π a hA hF => hS (h R F π a hA hF)

/-- Transport a derivation along equations of its three output components. -/
def castOut {DD : Decls} {FD : List FunDecl} {Θ : Theta} {Γ : TEnv} {Sg : LocSet} {C : CEnv}
    {A A₁ A₂ : AEnv} {N U N₁ N₂ U₁ U₂ : LocSet} {e : Expr} {t : LTy}
    (hA : A₁ = A₂) (hN : N₁ = N₂) (hU : U₁ = U₂)
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A₁, N₁, U₁, e, t⟩) :
    HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A₂, N₂, U₂, e, t⟩ := hA ▸ hN ▸ hU ▸ D

/-! ### The program -/

/-- The program file's variable `bx` (`vbx`, generated) is Common's `vy`, which the proofs use. -/
theorem vbx_eq : vbx = vy := rfl




/-- The `letregion`'s input environments (T-Program's bootstrap components). -/
def C0 : CEnv := Function.update (fun _ => none) (Loc.root aL rR) (some (.start rR tU))
noncomputable def A0 : AEnv := bootA decls ΘE rR aL
def N0 : LocSet := rootFamily decls ΘE aL rR

/-- The body's output `U`: the root `L7^{R3}` and `L^R`. -/
def Ubody : LocSet := {l7, lR}

local macro "wsimp" : tactic => `(tactic| simp [ρ3, l7, lF, lR, kB1, Pos.child, Pos.extend, Loc.root,
  rootFamily, bootA, constFam, famDescUpdate, famUpdate, AEnv.set, AEnv.start, AEnv.insertUnstarted,
  Function.update_apply, InFieldLinks, LocExpr.IsAdvField, aL, aL7, aL8, rR, rR3, kMkBox, kMkP,
  kMkU, kNil, Loc.mk.injEq, Pos.mk.injEq, AObs, C0, A0, N0, Key.mk.injEq,
  AtomFreshEnvs, RegionFreshEnvs, TEnv.atoms, TEnv.regions, LocSet.atoms, LocSet.regions, CEnv.atoms,
  CEnv.regions, AEnv.regionsOcc, locAtoms, locRegions, LocExpr.locs, LocExpr.bareRegions,
  regPathI_iff, regPathE_iff, inDescI_iff, pathOf_iff, typeAt_iff])

/-- The body of the `letregion`, at its premise (`Θ_{P;b}[R3 ↦ Box]`, the
bootstrap components with `A[R3 ↦ φ]`), with outputs `N'' = ∅` and
`U'' = {L7^{R3}, L^R}`. -/
theorem body_typed : ∃ A'', Nonempty (HasType decls [] ΘI
    ⟨fun _ => none, ∅, C0, A0.insertUnstarted rR3, N0, ∅, A'', ∅, Ubody, bodyE, ⟨tU, lR⟩⟩) := by
  refine ⟨_, ⟨castOut rfl ?hN ?hU
    (HasType.tStart _ _ _ _ _ _ _ _ _ aL7 rR3 tBox _ _ (by wsimp) ΘI_R3 ?f7 ?hN7 (by wsimp)
      (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vp tP lF _ _ _
        -- MkP at L7^{R3.(MkBox,1)}
        (HasType.tData _ _ _ _ _ _ kMkP aL7 (ρ3.child kB1) [] tP tBox [] (fun _ => aL7)
          (fun _ => aL7) (constFam decls ΘI rR3 aL7)
          inC_MkP ΘI_R3 typeAt_B1 rfl rfl
          (fun j h1 h2 => absurd h2 (by simp; omega))
          (fun h => absurd h (by simp))
          (fun k h1 h2 => absurd h2 (by simp; omega))
          (by wsimp) (by wsimp)
          (fun j h1 h2 => absurd h2 (by simp; omega))
          (fun π' h hne => by
            rcases (pathOf_iff _ _).1 h with h | ⟨h, -⟩
            · exact absurd h hne
            · exact absurd h (by decide))
          ⟨fun h => absurd h (by simp), fun _ => ⟨by wsimp, by wsimp⟩⟩
          (fun j h1 h2 => absurd h2 (by simp; omega))
          (fun t ht => absurd ht (by simp))
          (by wsimp)
          (fun j => absurd j.2 (by simp))
          (fun t => absurd t.2 (by simp)))
        -- letloc L8^{R3} = advanceField L7^{R3} (MkBox,1) beyond P@L7^{R3.(MkBox,1)}
        (HasType.tAdvField _ _ _ _ _ _ _ _ _ aL8 aL7 aL7 ρ3 kMkBox 1 tP _ _ _
          (by wsimp) (by wsimp) (by wsimp) (by wsimp) tof_B1
          ⟨le_rfl, rfl, fun _ => aL7, rfl, rfl, fun k h1 h2 => absurd h2 (by omega)⟩
          ?f8 ?hN8 (by wsimp) (Function.update_self _ _ _)
          (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vy tBox l7 _ _ _
            -- MkBox at L7^{R3}
            (HasType.tData _ _ _ _ _ _ kMkBox aL7 ρ3 [.var vp] tBox tBox [tP]
              (fun j => if j = 0 then aL7 else aL8) (fun _ => aL8) _
              inC_MkBox ΘI_R3 (.nil _) rfl rfl
              (fun j h1 h2 τj hτj => by
                have : j = 1 := by simp at h2; omega
                subst this; simp at hτj; subst hτj; wsimp)
              (fun h => absurd h (by simp))
              (fun k h1 h2 => absurd h2 (by simp; omega))
              (by wsimp) (by wsimp)
              (fun j h1 h2 => by
                have : j = 1 := by simp at h2; omega
                subst this; wsimp)
              (fun π' h hne Lx hLx => by
                rcases (pathOf_iff _ _).1 h with h | ⟨-, rfl⟩
                · exact absurd h hne
                · exfalso; revert hLx; wsimp)
              ⟨fun h => absurd h (by simp), fun _ => ⟨by wsimp, by wsimp⟩⟩
              (fun j h1 h2 => by
                have : j = 1 := by simp at h2; omega
                subst this; wsimp)
              (fun t ht => absurd ht (by simp))
              (Function.update_self _ _ _)
              (fun j => match j with
                | ⟨0, _⟩ => HasType.tVar _ _ _ _ _ _ vp tP tBox lF (by simp) (by simp)
                    ΘI_R3 typeAt_B1)
              (fun t => absurd t.2 (by simp)))
            -- MkU at L^R
            (HasType.tData _ _ _ _ _ _ kMkU aL ⟨rR, []⟩ [] tU tU [] (fun _ => aL) (fun _ => aL)
              (constFam decls ΘE rR aL)
              inC_MkU ΘI_R (.nil _) rfl rfl
              (fun j h1 h2 => absurd h2 (by simp; omega))
              (fun h => absurd h (by simp))
              (fun k h1 h2 => absurd h2 (by simp; omega))
              (by wsimp) (by wsimp)
              (fun j h1 h2 => absurd h2 (by simp; omega))
              (fun π' h hne => by
                rcases (pathOf_iff _ _).1 h with h | ⟨h, -⟩
                · exact absurd h hne
                · exact absurd h (by decide))
              ⟨fun h => absurd h (by simp), fun _ => ⟨by wsimp, by wsimp⟩⟩
              (fun j h1 h2 => absurd h2 (by simp; omega))
              (fun t ht => absurd ht (by simp))
              (by wsimp)
              (fun j => absurd j.2 (by simp))
              (fun t => absurd t.2 (by simp)))))))⟩⟩
  case f7 =>
    refine ⟨?_, ?_, ?_, (atomsIn_ins atomsIn_bootA).notin (by simp [aL, aL7]), ?_, ?_⟩ <;> wsimp
    rintro ⟨⟨a⟩, _⟩ h1; simp_all
  case hN7 => wsimp
  case f8 =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    rotate_left 3
    · refine AtomsIn.notin (S := {aL, aL7}) ?_ (by simp [aL, aL7, aL8])
      exact atomsIn_fdu (atomsIn_start (atomsIn_ins (atomsIn_mono atomsIn_bootA (by simp)))
        (by simp)) (by simp [AEnv.start, ρ3, Pos.child]) (by simp)
    all_goals wsimp
    all_goals first
      | (intro x le h; split_ifs at h <;> (cases h; simp_all))
      | (rintro ⟨⟨a⟩, ⟨⟨r⟩, p⟩⟩ hx; simp at hx ⊢; rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp)
  case hN8 => wsimp; exact ⟨1, le_rfl, le_rfl, by decide⟩
  case hN =>
    ext ⟨⟨a⟩, ⟨⟨r⟩, p⟩⟩; wsimp
    rintro (⟨rfl, rfl, rfl⟩ | ⟨⟨(⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩), h2⟩, -⟩) h4 h5 h6
    · exact absurd rfl (h5 1 le_rfl le_rfl (by simp) rfl)
    · exact absurd rfl (h6 rfl rfl)
    · exact absurd rfl (h4 rfl rfl)
    · exact absurd rfl (h2 rfl rfl)
  case hU =>
    ext ⟨⟨a⟩, ⟨⟨r⟩, p⟩⟩
    simp only [Ubody, Set.mem_insert_iff, Set.mem_singleton_iff]
    wsimp
    constructor
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨⟨rfl, rfl, rfl⟩, h⟩)
      · simp
      · simp
      · exact absurd rfl (h 1 le_rfl le_rfl rfl rfl)
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> simp


/-! ### What the body leaves at `R3`, and masking -/

/-- The body's output `U` at `R3` is exactly the root `L7^{R3}`. -/
theorem Ubody_at_R3 : {l | l ∈ Ubody ∧ l.pos.region = rR3} = {l7} := by
  ext l
  simp only [Ubody, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl, h⟩
    · rfl
    · exact absurd h (by decide)
  · rintro rfl; exact ⟨.inl rfl, rfl⟩

/-- The factored field location `L7^{R3.(MkBox,1)}` was consumed (by `MkBox`). -/
theorem lF_consumed : lF ∉ Ubody := by
  simp [Ubody, lF, l7, lR, ρ3, Pos.child, Loc.root]

/-- The roots premise holds at the body's output. -/
theorem Ubody_roots : ∀ l ∈ Ubody, l.pos.region = rR3 → l.pos.path = [] := by
  intro l hl _
  simp only [Ubody, Set.mem_insert_iff, Set.mem_singleton_iff] at hl
  rcases hl with rfl | rfl <;> rfl

/-- Masking removes `L7^{R3}`: the conclusion's `U` is `{L^R}`. -/
theorem masked : {l | l ∈ Ubody ∧ l.pos.region ≠ rR3} = {lR} := by
  ext l
  simp only [Ubody, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl, h⟩
    · exact absurd rfl h
    · rfl
  · rintro rfl; exact ⟨.inr rfl, by decide⟩

/-- The same holds for EVERY derivation of the body at the `letregion`'s
premise (inputs of T-Program, `Θ_{P;b}[R3 ↦ Box]`, any outputs and located
type): its output `U''` has exactly the root `L7^{R3}` at `R3`; the field
location `L7^{R3.(MkBox,1)}` is not in it. So the roots premise holds for
every derivation, and masking removes exactly `L7^{R3}`. -/
theorem body_output_at_R3 {A'' : AEnv} {N'' U'' : LocSet} {t : LTy}
    (D : HasType decls [] ΘI
      ⟨fun _ => none, ∅, C0, A0.insertUnstarted rR3, N0, ∅, A'', N'', U'', bodyE, t⟩) :
    {l | l ∈ U'' ∧ l.pos.region = rR3} = {l7} ∧ lF ∉ U'' := by
  cases D with
  | tStart _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA hτ hfresh' hN'' hres D =>
  cases D with
  | tLet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₁ D₂ =>
  cases D₁ with
  | tData _ _ _ _ _ _ _ _ _ _ τ₁ _ τs₁ _ _ _ hK₁ =>
  cases D₂ with
  | tAdvField _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA' hN' hS hU hty hchain hfr hN8 hres8 hF D =>
  cases D with
  | tLet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₃ D₄ =>
  cases D₃ with
  | tData _ _ _ _ _ _ _ _ _ _ τ₃ _ τs₃ _ _ _ hK₃ =>
  cases D₄ with
  | tData _ _ _ _ _ _ _ _ _ _ τ₄ _ τs₄ _ _ _ hK₄ =>
  have e₁ : τs₁ = [] := by
    rcases (inCtors_iff _ _ _).1 hK₁ with h | h | h | h <;>
      first | exact h.2.2 | exact absurd h.2.1 (by decide)
  have e₃ : τs₃ = [tP] := by
    rcases (inCtors_iff _ _ _).1 hK₃ with h | h | h | h <;>
      first | exact h.2.2 | exact absurd h.2.1 (by decide)
  have e₄ : τs₄ = [] := by
    rcases (inCtors_iff _ _ _).1 hK₄ with h | h | h | h <;>
      first | exact h.2.2 | exact absurd h.2.1 (by decide)
  subst e₁ e₃ e₄
  refine ⟨?_, ?_⟩
  · ext ⟨⟨a⟩, ⟨⟨r⟩, p⟩⟩
    simp [ρ3, Pos.child, kB1, l7, lF, aL, aL7, rR, rR3, kMkBox, kMkP, kMkU]
    constructor
    · rintro ⟨⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨⟨rfl, rfl, rfl⟩, h⟩, hr⟩
      · exact absurd hr (by decide)
      · exact ⟨rfl, rfl, rfl⟩
      · exact absurd rfl (h 1 le_rfl le_rfl rfl rfl)
    · rintro ⟨rfl, rfl, rfl⟩; simp
  · simp [ρ3, Pos.child, kB1, l7, lF, aL, aL7, rR, rR3, kMkBox, kMkP, kMkU]

theorem fresh_R3 : RegionFreshEnvs rR3 (fun _ => none) ∅ C0 A0 N0 ∅ := by
  refine ⟨notin_tenv_empty_r, by simp [LocSet.regions], ?_, ?_, ?_, by simp [LocSet.regions]⟩
  · rintro ⟨l, le, h, he⟩
    simp only [C0, Function.update_apply] at h
    split_ifs at h with hl
    · cases h; subst hl
      simp [Loc.root, LocExpr.locs, locRegions, LocExpr.bareRegions, rR, rR3] at he
  · simp [AEnv.regionsOcc, A0, bootA, rR, rR3]
  · rintro ⟨l, hl, he⟩
    simp only [N0, rootFamily, Set.mem_ofPred_eq] at hl
    rw [hl.2.1] at he; exact absurd he (by decide)

/-- The whole `letregion`, typed at `Θ_{P;b}` from the bootstrap components: its
output `U` is `{L^R}` and its output `N` is empty. -/
theorem letregion_typed : ∃ A', Nonempty (HasType decls [] ΘE
    ⟨fun _ => none, ∅, C0, A0, N0, ∅, A', ∅, {lR}, main, ⟨tU, lR⟩⟩) := by
  obtain ⟨A'', ⟨D⟩⟩ := body_typed
  exact ⟨_, ⟨castOut rfl rfl masked
    (HasType.tRegion _ _ _ _ _ _ _ _ _ rR3 tBox _ _ ΘE_R3 fresh_R3 D (show rR3 ≠ rR by decide)
      (fun l hl => by simp at hl) Ubody_roots)⟩⟩

theorem theta_eq {DD : Decls} {e : Expr} :
    programTheta ⟨DD, [], e⟩ b = ΘE := by
  funext R
  by_cases h : R = rR
  · subst h
    rw [Region.programTheta_of (b := b) (R := rR) (τ := tU) (fun R τ₁ τ₂ h₁ h₂ => ?_)
      (.inr (.inr ⟨rfl, rfl⟩))]
    · simp [ΘE]
    · simp [BRel] at h₁ h₂; rw [h₁.2, h₂.2]
  · rw [programTheta_none (fun τ hτ => ?_)]
    · simp [ΘE, h]
    · simp [BRel, b] at hτ; exact h hτ.1

theorem typableAt : TypableAt P b ⟨tU, lR⟩ := by
  obtain ⟨A', ⟨D⟩⟩ := letregion_typed
  show ∃ A' N' U', Nonempty (ProgType (programTheta ⟨decls, [], main⟩ b) P b.R b.L A' N' U' ⟨tU, lR⟩)
  rw [theta_eq]
  exact ⟨_, _, _, ⟨ProgType.tProg _ _ _ _ tU wfDecl (fun i => absurd i.2 (by simp [P]))
    List.nodup_nil ⟨by simp [P], rfl⟩ ΘE_R D (by simp) (fun l hl => by
      simp only [Set.mem_singleton_iff] at hl; subst hl; rfl)⟩⟩

theorem typable : Typable P b := typableAt.typable

theorem admitted : Admitted P b :=
  ⟨consistent_nofun rfl _, by unfold DeclaredAnnotations; decide,
    by unfold SinglyBound; decide, typable⟩

/-! ### Cursors (as in L05) -/

/-- The zero cursor of `Box`: `⟨0⟩` with `(MkBox,1) ↦ ⟨0⟩`. -/
def cB0 : Cursor := .mk 0 (Function.update (fun _ => none) kB1 (some (cN 0)))

theorem isCursor_P (i : ℕ) : IsCursor decls tP (cN i) :=
  .mk _ _ _ (fun _ => tP) (fun κ => by simp [inFac_iff, tP, tBox]) (by simp) (by simp)

theorem isCursor_Box (i : ℕ) (g : Cursor) (hg : IsCursor decls tP g) :
    IsCursor decls tBox (.mk i (Function.update (fun _ => none) kB1 (some g))) := by
  refine .mk _ _ _ (fun _ => tP) (fun κ => ?_) (fun κ c' h => ?_) (fun κ c' h => ?_)
  · by_cases h : κ = kB1 <;> simp [h, inFac_iff]
  · by_cases h' : κ = kB1
    · subst h'; exact tof_B1
    · simp [h'] at h
  · by_cases h' : κ = kB1
    · subst h'; simp at h; subst h; exact hg
    · simp [h'] at h

theorem hzeroBox : IsZeroCursor decls tBox cB0 := by
  refine .mk _ _ (fun _ => tP) (fun κ => ?_) (fun κ c' h => ?_) (fun κ c' h => ?_)
  · by_cases h : κ = kB1 <;> simp [h, inFac_iff]
  · by_cases h' : κ = kB1
    · subst h'; exact tof_B1
    · simp [h'] at h
  · by_cases h' : κ = kB1
    · subst h'; simp at h; subst h
      exact .mk _ _ (fun _ => tP) (fun κ => by simp [inFac_iff, tP, tBox]) (by simp) (by simp)
    · simp [h'] at h

/-- The zero cursor of `U`, `⟨0⟩`: the bootstrap cursor `c₀`. -/
theorem hzeroU : IsZeroCursor decls tU c0 :=
  .mk _ _ (fun _ => tU) (fun κ => by simp [inFac_iff, tU, tBox]) (by simp) (by simp)

theorem proj_cB0 : cB0.proj [kB1] = some (cN 0) := by simp [cB0, Cursor.proj]

/-! ### The run: eight steps -/

/-- The runtime region D-LetRegion allocates for `R3`, and the fresh atoms for
`L7` (D-LetLoc-Start) and `L8` (D-LetLoc-Advance-Field). -/
def rF3 : Region := ⟨20⟩
def aF7 : Atom := ⟨20⟩
def aF8 : Atom := ⟨21⟩

def ρR : Pos := ⟨rR, []⟩
def ρf : Pos := ⟨rF3, []⟩
/-- `F3.(MkBox,1)`, the factored field's position. -/
def ρfB1 : Pos := ρf.child kB1
/-- `F7^{F3.(MkBox,1)}`. -/
def lf : Loc := ⟨aF7, ρfB1⟩

def Θ1 : Theta := Function.update ΘE rF3 (some tBox)
@[simp] theorem Θ1_F3 : Θ1 rF3 = some tBox := by simp [Θ1]
@[simp] theorem Θ1_R : Θ1 rR = some tU := by simp [Θ1, ΘE, rR, rF3]

def M0 : MEnv := initM b c0
def M1 : MEnv := Function.update M0 (Loc.root aF7 rF3) (some cB0)
def MF : MEnv := Function.update M1 ⟨aF8, ρf⟩ (some (cB0.replace kB1 (cN 1)))

def S1 : Store := [(⟨ρfB1, 0⟩, kMkP)]
def S2 : Store := S1 ++ [(⟨ρf, 0⟩, kMkBox)]
def SFin : Store := S2 ++ [(⟨ρR, 0⟩, kMkU)]

/-- `let bx : Box@a^{r} = MkBox a^{r} [v] in MkU L^R []`. -/
def rootAt (a : Atom) (r : Region) (v : Val) : Expr :=
  .letE vy ⟨tBox, ⟨a, ⟨r, []⟩⟩⟩ (.datacon kMkBox ⟨a, ⟨r, []⟩⟩ [v]) (.datacon kMkU lR [])
/-- The `letloc`'s body at atom `a`, region `r`. -/
def restAt (a : Atom) (r : Region) : Expr :=
  .letE vp ⟨tP, ⟨a, (⟨r, []⟩ : Pos).child kB1⟩⟩ (.datacon kMkP ⟨a, (⟨r, []⟩ : Pos).child kB1⟩ [])
    (.letloc ⟨aL8, ⟨r, []⟩⟩ (.advField ⟨a, ⟨r, []⟩⟩ kMkBox 1 ⟨tP, ⟨a, (⟨r, []⟩ : Pos).child ⟨kMkBox, 1⟩⟩⟩)
      (rootAt a r (.var vp)))

def e1 : Expr := .letloc (Loc.root aL7 rF3) (.start rF3 tBox) (restAt aL7 rF3)
def e2 : Expr := restAt aF7 rF3
def e3 : Expr :=
  .letE vp ⟨tP, lf⟩ (.val (.locval lf))
    (.letloc ⟨aL8, ρf⟩ (.advField ⟨aF7, ρf⟩ kMkBox 1 ⟨tP, ⟨aF7, ρf.child ⟨kMkBox, 1⟩⟩⟩)
      (rootAt aF7 rF3 (.var vp)))
def e4 : Expr :=
  .letloc ⟨aL8, ρf⟩ (.advField ⟨aF7, ρf⟩ kMkBox 1 ⟨tP, ⟨aF7, ρf.child ⟨kMkBox, 1⟩⟩⟩)
    (rootAt aF7 rF3 (.locval lf))
def e5 : Expr := rootAt aF7 rF3 (.locval lf)
def e6 : Expr := .letE vy ⟨tBox, ⟨aF7, ρf⟩⟩ (.val (.locval ⟨aF7, ρf⟩)) (.datacon kMkU lR [])
def e7 : Expr := .datacon kMkU lR []
def vFin : Expr := .val (.locval lR)

local macro "esimp" : tactic => `(tactic| simp [Ctx.fill, RegRen.expr, RegRen.loc, RegRen.pos,
  Region.rename, AtomRen.expr, AtomRen.loc, Atom.rename, Loc.mapAtom, Expr.mapLocs,
  LocExpr.mapLocs, Val.mapLocs, LTy.mapLoc, Loc.root, Expr.subst1, Expr.substV, Val.substV,
  vecSubst, dropVars, rangeVars, Expr.freeVars, Val.vars, renameBinders, overlay, main, bodyE,
  eRoot, rootAt, restAt, e1, e2, e3, e4, e5, e6, e7, lf, ρfB1, ρf, ρ3, l7, lF, lR, Pos.child,
  kB1, rR, rR3, rF3, aL, aL7, aL8, aF7, vp, vy, vbx])

theorem M1_F7 : M1 ⟨aF7, ρf⟩ = some cB0 := by simp [M1, Loc.root, ρf]
theorem MF_F7 : MF ⟨aF7, ρf⟩ = some cB0 := by
  rw [MF, Function.update_of_ne (by simp [aF7, aF8])]; exact M1_F7
theorem MF_L : MF ⟨aL, ρR⟩ = some c0 := by
  simp [MF, M1, M0, initM, b, Loc.root, ρR, ρf, aL, aF7, aF8, rR, rF3]

/-- 1. D-LetRegion: `R3` becomes the fresh runtime region `F3 ↦ Box`. -/
theorem step1 : Nonempty (Step decls [] ΘE [] M0 main Θ1 [] M0 e1) :=
  step_eq (Step.ctx .hole _ _ _ main _ _ _ _
    (BStep.letRegion ΘE [] M0 rR3 tBox _ rF3
      ⟨by simp [Store.regions], notin_initM_r (by decide), by decide, by simp [funsRegions],
        by simp [ΘE, rR, rF3]⟩ (by open_region))) rfl rfl (by esimp)

/-- 2. D-LetLoc-Start: `L7` becomes `F7`, bound at the zero cursor of `Box`. -/
theorem step2 : Nonempty (Step decls [] Θ1 [] M0 e1 Θ1 [] M1 e2) :=
  step_eq (Step.ctx .hole _ _ _ e1 _ _ _ _
    (BStep.letLocStart Θ1 [] M0 aL7 rF3 tBox _ aF7 cB0 Θ1_F3 hzeroBox
      ⟨notin_initM_a (by decide), by decide, by simp [funsAtoms]⟩ (by open_atom))) rfl rfl (by esimp)

/-- 3. D-DataConstructor: `MkP` at `F7^{F3.(MkBox,1)}`; `M` resolves it through
the zero cursor's entry at `(MkBox,1)`, cell `F3.(MkBox,1)[0]`. -/
theorem step3 : Nonempty (Step decls [] Θ1 [] M1 e2 Θ1 S1 M1 e3) :=
  step_eq (Step.ctx (.letC vp ⟨tP, lf⟩ .hole _) _ _ _ (.datacon kMkP lf []) _ _ _ _
    (BStep.dataCon Θ1 [] M1 kMkP lf [] 0 (fun _ => none)
      ⟨[], [kB1], tBox, tBox, cB0, M1_F7, rfl, Θ1_F3, .nil _,
        (pathOf_iff _ _).2 (.inr ⟨rfl, rfl⟩), proj_cB0⟩)) rfl rfl rfl

/-- 4. D-Let-Val for `p`. -/
theorem step4 : Nonempty (Step decls [] Θ1 S1 M1 e3 Θ1 S1 M1 e4) :=
  step_eq (Step.ctx .hole _ _ _ e3 _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))) rfl rfl (by esimp)

/-- The traversal of the written payload `MkP` at `F3.(MkBox,1)`, from `⟨0⟩` to `⟨1⟩`. -/
def vwfP (S : Store) (h : Holds S ρfB1 0 kMkP) : VWF decls S ρfB1 (cN 0) tP (cN 1) :=
  VWF.data ρfB1 0 (fun _ => none) tP kMkP [] 0 0 (fun _ => cN 0) (fun j => j.elim0)
    (fun j => j.elim0) (fun _ => cN 1) (isCursor_P 0) h inC_MkP rfl rfl rfl (fun j => j.elim0)
    (fun j => j.elim0) (fun j => j.elim0) rfl (fun k => k.elim0)

/-- 5. D-LetLoc-Advance-Field: `L8` becomes `F8`, at `c₀[(MkBox,1) := ⟨1⟩]`, the
cursor after traversing the written `MkP`. -/
theorem step5 : Nonempty (Step decls [] Θ1 S1 M1 e4 Θ1 S1 MF e5) :=
  step_eq (Step.ctx .hole _ _ _ e4 _ _ _ _
    (BStep.letLocField (hwo := by decide) Θ1 S1 M1 aL8 aF7 aF7 ρf kMkBox 1 tP _ aF8 cB0 (cN 0) (cN 1)
      ⟨[], [], tBox, tBox, cB0, M1_F7, rfl, Θ1_F3, .nil _, .nil _, rfl⟩ proj_cB0
      (vwfP S1 ⟨0, rfl⟩)
      ⟨notin_M_update (notin_initM_a (by decide)) (by decide), by decide, by simp [funsAtoms]⟩ (by open_atom)))
    rfl rfl (by esimp)

/-- 6. D-DataConstructor: `MkBox` at `F7^{F3}`, cell `F3.ε[0]`. -/
theorem step6 : Nonempty (Step decls [] Θ1 S1 MF e5 Θ1 S2 MF e6) :=
  step_eq (Step.ctx (.letC vy ⟨tBox, ⟨aF7, ρf⟩⟩ .hole _) _ _ _
    (.datacon kMkBox ⟨aF7, ρf⟩ [.locval lf]) _ _ _ _
    (BStep.dataCon Θ1 S1 MF kMkBox ⟨aF7, ρf⟩ [.locval lf] 0 _
      ⟨[], [], tBox, tBox, cB0, MF_F7, rfl, Θ1_F3, .nil _, .nil _, rfl⟩)) rfl rfl rfl

/-- 7. D-Let-Val for `bx` (unused). -/
theorem step7 : Nonempty (Step decls [] Θ1 S2 MF e6 Θ1 S2 MF e7) :=
  step_eq (Step.ctx .hole _ _ _ e6 _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))) rfl rfl (by esimp)

/-- 8. D-DataConstructor: `MkU` at `L^R`, cell `R.ε[0]`. -/
theorem step8 : Nonempty (Step decls [] Θ1 S2 MF e7 Θ1 SFin MF vFin) :=
  step_eq (Step.ctx .hole _ _ _ e7 _ _ _ _
    (BStep.dataCon Θ1 S2 MF kMkU lR [] 0 _
      ⟨[], [], tU, tU, c0, MF_L, rfl, Θ1_R, .nil _, .nil _, rfl⟩)) rfl rfl rfl

/-- The run, in exactly 8 steps: the step lemmas above, counted. -/
theorem run_steps : SoCal.Exec.NSteps P.decls P.funs 8 (programTheta P b) [] (initM b c0) P.main
    Θ1 SFin MF vFin := by
  rw [show programTheta P b = ΘE from theta_eq]
  exact .succ step1 <| .succ step2 <| .succ step3 <| .succ step4 <| .succ step5 <|
    .succ step6 <| .succ step7 <| .succ step8 <| .zero _ _ _ _

/-- The run from `⟨Θ_{P;b}; ε; {L^R ↦ c₀}; e₀⟩` to `locval(L^R)`: eight steps. -/
theorem run : MultiStep P.decls P.funs (programTheta P b) [] (initM b c0) P.main
    Θ1 SFin MF vFin :=
  run_steps.multi

/-- The final store: `MkP` at `F3.(MkBox,1)[0]`, `MkBox` at `F3.ε[0]` (both in the
temporary region's runtime region), and the result `MkU` at `R.ε[0]`. -/
theorem final_store : SFin = [(⟨⟨rF3, [⟨kMkBox, 1⟩]⟩, 0⟩, kMkP), (⟨⟨rF3, []⟩, 0⟩, kMkBox),
    (⟨⟨rR, []⟩, 0⟩, kMkU)] := rfl

/-- The final `Θ` is `Θ_{P;b}[F3 ↦ Box]`, and `F3` was not in `dom Θ_{P;b}`. -/
theorem final_theta : Θ1 = Function.update (programTheta P b) rF3 (some tBox) ∧
    programTheta P b rF3 = none := by
  rw [show programTheta P b = ΘE from theta_eq]
  exact ⟨rfl, by simp [ΘE, rR, rF3]⟩

def vwfResult : VWF decls SFin ρR c0 tU (cN 1) :=
  VWF.data ρR 0 (fun _ => none) tU kMkU [] 0 0 (fun _ => cN 0) (fun j => j.elim0)
    (fun j => j.elim0) (fun _ => cN 1)
    (.mk _ _ _ (fun _ => tU) (fun κ => by simp [inFac_iff, tU, tBox]) (by simp) (by simp))
    ⟨2, rfl⟩ inC_MkU rfl rfl rfl (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) rfl
    (fun k => k.elim0)

/-- The result reads `MkU` at `R.ε[0]`. -/
theorem result_reads : vwfResult.reads = {⟨ρR, 0⟩} ∧ Holds SFin ρR 0 kMkU :=
  ⟨by simp [vwfResult, VWF.reads], ⟨2, rfl⟩⟩

/-- The traversal of `Box` from the zero cursor at `F3.ε` over the final store:
`MkBox` at `F3.ε[0]`, then the factored field's `MkP` at `F3.(MkBox,1)[0]`. -/
def vwfLocal : VWF decls SFin ρf cB0 tBox (cB0.replace kB1 (cN 1)).tagNext :=
  VWF.data ρf 0 _ tBox kMkBox [tP] 1 0 (fun j => if j.1 = 0 then cB0 else cB0.replace kB1 (cN 1))
    (fun _ => cN 0) (fun _ => cN 1) (fun _ => (cB0.replace kB1 (cN 1)).tagNext)
    (isCursor_Box 0 _ (isCursor_P 0)) ⟨1, rfl⟩ inC_MkBox (by simp) rfl rfl
    (fun j => match j with | ⟨0, _⟩ => proj_cB0)
    (fun j => match j with | ⟨0, _⟩ => vwfP SFin ⟨0, rfl⟩)
    (fun j => match j with | ⟨0, _⟩ => rfl) rfl (fun k => k.elim0)

/-- The temporary region's contents read back as `MkBox MkP`. -/
theorem local_reads : Nonempty (VWF decls SFin ρf cB0 tBox (cB0.replace kB1 (cN 1)).tagNext) ∧
    Holds SFin ρf 0 kMkBox ∧ Holds SFin ρfB1 0 kMkP := ⟨⟨vwfLocal⟩, ⟨1, rfl⟩, ⟨0, rfl⟩⟩

/-! ### Type safety (`thm_type_safety`, via `TypableAt.initial`, `TypableAt.final`) -/

/-- The initial configuration `⟨Θ_{P;b}; ε; {L^R ↦ c₀}; e₀⟩` is well formed
at the result type `U` (lem:initial-cfgwf, read off thm:type-safety), from
`admitted` and the zero cursor. -/
theorem safe_initial : CfgWF P.decls P.funs (programTheta P b) b [] (initM b c0) P.main tU :=
  typableAt.initial admitted hzeroU

/-- thm:type-safety at `run`: the configuration it reaches extends `Θ_{P;b}`,
is well formed at `U`, and, being a value, is final. -/
theorem safe_final : Theta.Ext (programTheta P b) Θ1 ∧
    CfgWF P.decls P.funs Θ1 b SFin MF vFin tU ∧ vFin.IsVal :=
  typableAt.final admitted hzeroU run trivial

/-! ### The catalog's claims

Each theorem below states one claim of `mechanization/examples/programs/L26.claims.json` in the
shape `SoCal.Examples.Claim` gives its kind; `SoCal.Examples.Programs.Claims` (generated) checks it
against the claims file. Admission is `admitted` itself. -/

section claims

open SoCal.Exec

/-- Claim `L26.execution`: the run `run_steps` reaches `locval(L^R)` in exactly 8 steps; its final
store `SFin` (`final_store`) has 3 events in all, writes no address twice, has these events at `R`
(the bootstrap region; the others are in the regions the run allocated), and reads `MkU` from `R.ε`
(`vwfResult`): one final configuration. -/
theorem claim_execution : Claim.ExecStepsStore P b 8 3
    [(⟨⟨rR, []⟩, 0⟩, kMkU)]
    (.node kMkU []) :=
  ⟨c0, hzeroU, _, _, _, run_steps, rfl, rfl, by decide, _, vwfResult, rfl⟩

/-- Claim `L26.type-safety`: `thm_type_safety` from the initial configuration. -/
theorem claim_type_safety : Claim.TypeSafety P b := Claim.TypeSafety.of_admitted admitted (hzeroU)

end claims

end SoCal.Examples.Legal.L26
