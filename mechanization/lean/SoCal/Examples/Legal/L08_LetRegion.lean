/-
L08 (legal source program): `letregion` and `start`.

Purpose. The main expression opens a local region `R2`, starts it at a new
location `L5^{R2}`, writes one `MkU` there (bound to `q`, unused), and returns
a `MkU` written at the bootstrap location `L^R`. It exercises T-LetRegion
(the region enters `A` unstarted), T-LetLoc-Start (the region becomes started
at the constant family of `L5`, and `L5^{R2}` joins `N`), T-Let,
T-DataConstructor in two regions, and D-LetRegion (a fresh region `F^R` is
picked, `Θ` extended, and `R2` renamed through the body), D-LetLoc-Start,
D-DataConstructor, D-Let-Val, D-DataConstructor.

The annotation `U` is the local region's type. `B(P;b)` has no `letregion`
family, so `Θ_{P;b} = {R ↦ U}` and `R2 ∉ dom Θ_{P;b}` (T-LetRegion's premise);
T-LetRegion reads the body at `Θ_{P;b}[R2 ↦ U]` (`Θ2`), where
T-LetLoc-Start's `start R2 : U` asks `Θ(R2) = U`, and its conclusion masks `R2`
out of the outputs. D-LetRegion's fresh region `RF` gets `RF ↦ U`. That the
annotation is also the result type `U` is a coincidence of this program:
T-LetRegion's annotation and result type are independent (`HasType.tRegion`
has no premise `t.ty = τ`). The probe `Probe.Q τa`
writes a `Nat` in `R2` under annotation `τa`; it is typable exactly when
`τa = Nat` (`Probe.scratch_region_typable_iff`), and then admitted (it is L17).

Listing: generated on its page from `mechanization/examples/programs/L08.program.json`. The
program data (`decls`, `main`, `P`, `b`) are generated into `SoCal.Examples.Programs.L08`; the
templates `letBody` and `startBody` stay here, and `main_eq` ties them to the generated `main`.

Classification: legal source program. Proved: `Admitted P b`; a five-step run
to `locval(L^R)`, whose first step extends `Θ` with the fresh region
`RF ↦ U` (`RF` = `rF`) and whose second binds the fresh atom `F^{RF}`
(`F` = `aF`) at the zero cursor; final store
`[(RF.ε[0], MkU), (R.ε[0], MkU)]`; traversals reading `MkU` back in both
regions; `thm_type_safety` at the initial and final configurations. Probe:
`Probe.scratch_region_rejected : ∀ τa, τa ≠ Nat → ¬ Typable (Probe.Q τa) b`
(T-LetLoc-Start's `Θ(R2) = Nat`), `Probe.scratch_region_admitted :
Admitted (Probe.Q Nat) b`, and `Probe.scratch_region_typable_iff`.
-/
import SoCal.Examples.CommonSafety
import SoCal.Examples.ClaimShapes
import SoCal.Examples.Programs.L08
import SoCal.Examples.Legal.L17_TempRegion

namespace SoCal.Examples.Legal.L08

open SoCal SoCal.Examples

/-- The fresh region D-LetRegion picks for `R2`. -/
def rF : Region := ⟨2⟩
/-- The fresh atom D-LetLoc-Start picks for `L5`. -/
def aF : Atom := ⟨6⟩
def ρ0 : Pos := ⟨rR, []⟩
def ρ2 : Pos := ⟨rR2, []⟩

/-- The body under the `letloc`, at a region `r` for `R2`. -/
def letBody (a : Atom) (r : Region) : Expr :=
  .letE vq ⟨tU, Loc.root a r⟩ (.datacon kMkU (Loc.root a r) []) (.datacon kMkU (Loc.root aL rR) [])

def startBody (r : Region) : Expr := .letloc (Loc.root aL5 r) (.start r tU) (letBody aL5 r)

/-- The generated `main` is the template at `R2`. -/
theorem main_eq : main = .letregion rR2 tU (startBody rR2) := rfl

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

/-- `B(P;b)` is the bootstrap pair alone: `B(P;b)` has no `letregion`
family. -/
theorem brel_iff {R : Region} {τ : Ty} : BRel P b R τ ↔ R = rR ∧ τ = tU := by
  simp [BRel, P, b]

theorem hcons : ConsistentAnnotations P b := by
  intro R τ₁ τ₂ h₁ h₂
  rw [brel_iff.1 h₁ |>.2, brel_iff.1 h₂ |>.2]

/-- `Θ_{P;b} = {R ↦ U}`. The local region `R2` is not in `dom Θ_{P;b}`
(T-LetRegion reads the body at `Θ_{P;b}[R2 ↦ U]`, `Θ2`). -/
theorem theta_iff {R : Region} {τ : Ty} :
    programTheta P b R = some τ ↔ R = rR ∧ τ = tU :=
  ⟨fun h => brel_iff.1 (brel_of_programTheta h), fun h => programTheta_of hcons (brel_iff.2 h)⟩

theorem hΘ : programTheta P b rR = some tU := theta_iff.2 ⟨rfl, rfl⟩

theorem theta_none {R : Region} (h : R ≠ rR) : programTheta P b R = none := by
  cases h' : programTheta P b R with
  | none => rfl
  | some τ => exact absurd (theta_iff.1 h').1 h

/-- `R2 ∉ dom Θ_{P;b}`: T-LetRegion's premise `Θ(R2) = none`. -/
theorem hΘ2_none : programTheta P b rR2 = none := theta_none (by decide)

theorem hΘF : programTheta P b rF = none := theta_none (by decide)

/-- `Θ` inside the `letregion`: `Θ_{P;b}[R2 ↦ U]`, the annotation's type. -/
noncomputable abbrev Θ2 : Theta := Function.update (programTheta P b) rR2 (some tU)

theorem theta2_iff {R : Region} {τ : Ty} :
    Θ2 R = some τ ↔ (R = rR2 ∨ R = rR) ∧ τ = tU := by
  by_cases h : R = rR2
  · subst h; simp [Θ2, eq_comm]
  · simp [Θ2, theta_iff, h]

/-- `R2 ↦ U` holds in the body's `Θ2`, not in `Θ_{P;b}`. -/
theorem hΘ2 : Θ2 rR2 = some tU := theta2_iff.2 ⟨.inl rfl, rfl⟩

theorem hΘ2R : Θ2 rR = some tU := theta2_iff.2 ⟨.inr rfl, rfl⟩

theorem hdecl : DeclaredAnnotations P b := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [P, main, Expr.letregions]; exact ⟨_, List.mem_singleton_self _, rfl⟩
  · simp [P, main, Expr.starts, LocExpr.starts]
    exact ⟨_, List.mem_singleton_self _, rfl⟩
  · simp [P]
  · exact ⟨_, List.mem_singleton_self _, rfl⟩

theorem hsb : SinglyBound P.main P.funs b.L b.R := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro ab hab
    simp [P, main, Expr.atomBinders] at hab
    subst hab
    decide
  · intro rb hrb
    simp [P, main, Expr.regionBinders] at hrb
    subst hrb
    decide
  · intro i hi; simp [P] at hi

/-- At `Θ_{P;b}` only `R` has paths; at `Θ2` both `R2` and `R` do
(`regPath2_iff`). -/
theorem regPath_iff {R : Region} {π : Path} :
    RegPath decls (programTheta P b) R π ↔ R = rR ∧ π = [] := by
  simp [RegPath, theta_iff, pathOf_iff]

theorem regPath2_iff {R : Region} {π : Path} :
    RegPath decls Θ2 R π ↔ (R = rR2 ∨ R = rR) ∧ π = [] := by
  simp [RegPath, theta2_iff, pathOf_iff]

/-- At `Θ_{P;b}` only `R` has descendants; at `Θ2` both `R2` and `R` do
(`inDesc2_iff`). -/
theorem inDesc_iff {R : Region} {π π' : Path} :
    InDesc decls (programTheta P b) R π π' ↔ R = rR ∧ π = [] ∧ π' = [] := by
  constructor
  · rintro ⟨τR, τp, πc, h1, h2, h3, rfl⟩
    obtain ⟨hR, rfl⟩ := theta_iff.1 h1
    obtain ⟨rfl, rfl⟩ := typeAt_iff.1 h2
    obtain rfl := (pathOf_iff _).1 h3
    exact ⟨hR, rfl, rfl⟩
  · rintro ⟨hR, rfl, rfl⟩
    exact ⟨tU, tU, [], theta_iff.2 ⟨hR, rfl⟩, .nil _, .nil _, rfl⟩

theorem inDesc2_iff {R : Region} {π π' : Path} :
    InDesc decls Θ2 R π π' ↔ (R = rR2 ∨ R = rR) ∧ π = [] ∧ π' = [] := by
  constructor
  · rintro ⟨τR, τp, πc, h1, h2, h3, rfl⟩
    obtain ⟨hR, rfl⟩ := theta2_iff.1 h1
    obtain ⟨rfl, rfl⟩ := typeAt_iff.1 h2
    obtain rfl := (pathOf_iff _).1 h3
    exact ⟨hR, rfl, rfl⟩
  · rintro ⟨hR, rfl, rfl⟩
    exact ⟨tU, tU, [], theta2_iff.2 ⟨hR, rfl⟩, .nil _, .nil _, rfl⟩

theorem hzero : IsZeroCursor P.decls b.τ c0 :=
  .mk _ _ (fun _ => tU) (fun κ => by simpa using not_inFac κ : ∀ κ, _ ↔ InFac decls tU κ)
    (by simp) (by simp)

attribute [local simp] regPath_iff inDesc_iff regPath_update inDesc_update typeAt_iff pathOf_iff
  theta_iff hΘ

local macro "wsimp" : tactic => `(tactic| simp [ρ0, ρ2, Loc.root, rootFamily, bootA, constFam,
  famDescUpdate, AEnv.set, AEnv.start, AEnv.insertUnstarted, AEnv.remove, Function.update_apply,
  InFieldLinks,
  LocExpr.IsAdvField, aL, aL5, rR, rR2, Loc.mk.injEq, Pos.mk.injEq, AtomFreshEnvs,
  RegionFreshEnvs, TEnv.atoms, TEnv.regions, LocSet.atoms, LocSet.regions, CEnv.atoms,
  CEnv.regions, AEnv.atoms, AEnv.regionsOcc, locAtoms, locRegions, LocExpr.locs,
  LocExpr.bareRegions, AObs])

/-! ### The T-Program derivation -/

/-- `A` inside the `letloc`: `{R ↦ F_L, R2 ↦ F_{L5}}`. -/
noncomputable def A1 : AEnv :=
  ((bootA decls (programTheta P b) rR aL).insertUnstarted rR2).start decls Θ2 rR2 aL5

/-- The allocation environment after the `letloc` and before the `let`, with
the family at `R` still the bootstrap's. -/
theorem A1_R : A1 rR = some (.started (constFam decls (programTheta P b) rR aL)) := by
  simp [A1, AEnv.start, AEnv.insertUnstarted, bootA, rR, rR2]

theorem A1_R2 : A1 rR2 = some (.started (constFam decls Θ2 rR2 aL5)) := by
  simp [A1, AEnv.start]

theorem hprog : ∃ A' N' U', Nonempty
    (ProgType (programTheta P b) P b.R b.L A' N' U' ⟨tU, Loc.root aL rR⟩) := by
  refine ⟨_, _, _, ⟨ProgType.tProg _ _ _ _ tU wfDecl (fun i => absurd i.2 (by simp))
    List.nodup_nil ⟨by simp, by simp [main, Expr.locvals]⟩ hΘ
    (HasType.tRegion _ _ _ _ _ _ _ _ _ rR2 tU _ ⟨tU, Loc.root aL rR⟩ hΘ2_none ?hfreshR
      (HasType.tStart _ _ _ _ _ _ _ _ _ aL5 rR2 tU _ _ ?hAphi hΘ2 ?hfreshL ?hN'' (by wsimp)
        (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vq tU (Loc.root aL5 rR2) _ _ _
          (HasType.tData _ _ _ _ _ _ kMkU aL5 ρ2 [] tU tU [] (fun _ => aL5) (fun _ => aL5)
            (constFam decls Θ2 rR2 aL5)
            inC_MkU hΘ2 (.nil _) rfl rfl
            (fun j h1 h2 => absurd h2 (by simp; omega))
            (fun h => absurd h (by simp))
            (fun k h1 h2 => absurd h2 (by simp; omega))
            (by wsimp) (by wsimp)
            (fun j h1 h2 => absurd h2 (by simp; omega))
            (fun π' h hne => absurd ((pathOf_iff _).1 h) hne)
            ⟨fun h => absurd h (by simp), fun _ => ⟨by wsimp, by wsimp⟩⟩
            (fun j h1 h2 => absurd h2 (by simp; omega))
            (fun t ht => absurd ht (by simp))
            A1_R2
            (fun j => absurd j.2 (by simp))
            (fun t => absurd t.2 (by simp)))
          (HasType.tData _ _ _ _ _ _ kMkU aL ρ0 [] tU tU [] (fun _ => aL) (fun _ => aL)
            (constFam decls (programTheta P b) rR aL)
            inC_MkU hΘ2R (.nil _) rfl rfl
            (fun j h1 h2 => absurd h2 (by simp; omega))
            (fun h => absurd h (by simp))
            (fun k h1 h2 => absurd h2 (by simp; omega))
            (by wsimp) (by wsimp)
            (fun j h1 h2 => absurd h2 (by simp; omega))
            (fun π' h hne => absurd ((pathOf_iff _).1 h) hne)
            ⟨fun h => absurd h (by simp), fun _ => ⟨by wsimp, by wsimp⟩⟩
            (fun j h1 h2 => absurd h2 (by simp; omega))
            (fun t ht => absurd ht (by simp))
            (by rw [AEnv.set, Function.update_of_ne (by decide)]; exact A1_R)
            (fun j => absurd j.2 (by simp))
            (fun t => absurd t.2 (by simp)))))
      (by decide) ?hNR ?hUR)
    ?hdisch ?hroot⟩⟩
  case hfreshR => wsimp; intro x _ h _; simp [h]
  case hAphi => wsimp
  case hfreshL =>
    wsimp
    refine ⟨fun R F h π hF => ?_, fun x h _ _ => by simp [h]⟩
    split_ifs at h
    · cases h
    · cases h; unfold constFam at hF; split_ifs at hF; simp at hF
  case hN'' => wsimp
  case hNR =>
    wsimp
    rintro ⟨a, ⟨r, p⟩⟩ (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) hne1 hne2 <;> simp_all
  case hUR => wsimp
  case hdisch => ext ⟨a, r, p⟩; wsimp; intro h1 h2 h3; simp [h1, h2, h3]
  case hroot => wsimp

theorem typable : Typable P b := by
  obtain ⟨A', N', U', h⟩ := hprog
  exact ⟨A', N', U', _, h⟩

theorem admitted : Admitted P b := ⟨hcons, hdecl, hsb, typable⟩

/-! ### The run: five steps -/

/-- `ms_cons`, counting the step. -/
theorem ns_cons {DD : Decls} {FD : List FunDecl} {k : ℕ} {Θ Θ₁ Θ₂ : Theta} {S S₁ S₂ : Store}
    {M M₁ M₂ : MEnv} {e e₁ e₁' e₂ : Expr} (h : Nonempty (Step DD FD Θ S M e Θ₁ S₁ M₁ e₁))
    (he : e₁ = e₁') (r : SoCal.Exec.NSteps DD FD k Θ₁ S₁ M₁ e₁' Θ₂ S₂ M₂ e₂) :
    SoCal.Exec.NSteps DD FD (k + 1) Θ S M e Θ₂ S₂ M₂ e₂ := by
  subst he; exact .succ h r

theorem ms_cons {DD : Decls} {FD : List FunDecl} {Θ Θ₁ Θ₂ : Theta} {S S₁ S₂ : Store}
    {M M₁ M₂ : MEnv} {e e₁ e₁' e₂ : Expr} (h : Nonempty (Step DD FD Θ S M e Θ₁ S₁ M₁ e₁))
    (he : e₁ = e₁') (r : MultiStep DD FD Θ₁ S₁ M₁ e₁' Θ₂ S₂ M₂ e₂) :
    MultiStep DD FD Θ S M e Θ₂ S₂ M₂ e₂ := by
  subst he; obtain ⟨h⟩ := h; exact .step _ _ _ _ _ _ _ _ _ _ _ _ h r

/-- `Θ` after D-LetRegion: `Θ_{P;b}` extended with the fresh `RF ↦ U`. -/
noncomputable def ΘF : Theta := Function.update (programTheta P b) rF (some tU)

def M0 : MEnv := initM b c0
/-- After D-LetLoc-Start: `{L^R ↦ ⟨0⟩, F^{RF} ↦ ⟨0⟩}`. -/
def M1 : MEnv := Function.update M0 (Loc.root aF rF) (some c0)

def S1 : Store := [(⟨⟨rF, []⟩, 0⟩, kMkU)]
def SFin : Store := [(⟨⟨rF, []⟩, 0⟩, kMkU), (⟨ρ0, 0⟩, kMkU)]
def eFin : Expr := .val (.locval (Loc.root aL rR))

/-- `R2` is not in `dom Θ_{P;b}`, so not in `dom ΘF`. -/
theorem ΘF_iff {R : Region} {τ : Ty} : ΘF R = some τ ↔ (R = rF ∨ R = rR) ∧ τ = tU := by
  unfold ΘF
  by_cases h : R = rF
  · subst h; simp [eq_comm]
  · simp [theta_iff, h]

theorem hΘF_F : ΘF rF = some tU := ΘF_iff.2 ⟨.inl rfl, rfl⟩
theorem hΘF_R : ΘF rR = some tU := ΘF_iff.2 ⟨.inr rfl, rfl⟩

theorem ren_region : RegRen.expr rR2 rF (startBody rR2) = startBody rF := by
  simp [RegRen.expr, startBody, letBody, Expr.mapLocs, LocExpr.mapLocs, RegRen.loc, RegRen.pos,
    Region.rename, Loc.root, LTy.mapLoc, rR, rR2, rF]

theorem ren_atom : AtomRen.expr aL5 aF (letBody aL5 rF) = letBody aF rF := by
  simp [AtomRen.expr, letBody, Expr.mapLocs, AtomRen.loc, Loc.mapAtom, Atom.rename, Loc.root,
    LTy.mapLoc, aL, aL5, aF]

theorem notin_M0_atoms {a : Atom} (ha : a ≠ aL) : a ∉ M0.atoms := by
  rintro ⟨l, hl, he⟩
  by_cases h : l = Loc.root aL rR
  · subst h; exact ha he.symm
  · simp [M0, initM, Function.update_of_ne h] at hl

theorem notin_M0_regions {r : Region} (hr : r ≠ rR) : r ∉ M0.regions := by
  rintro ⟨l, hl, he⟩
  by_cases h : l = Loc.root aL rR
  · subst h; exact hr he.symm
  · simp [M0, initM, Function.update_of_ne h] at hl

theorem hzeroU : IsZeroCursor decls tU c0 := hzero

/-- The run, in exactly 5 steps (D-LetRegion, D-LetLoc-Start, D-DataConstructor, D-Let-Val,
D-DataConstructor). -/
theorem run_steps : SoCal.Exec.NSteps P.decls P.funs 5 (programTheta P b) [] (initM b c0) P.main
    ΘF SFin M1 eFin := by
  -- 1. D-LetRegion, fresh region `RF`
  refine ns_cons ⟨Step.ctx .hole _ _ _ main _ _ _ _
    (BStep.letRegion (programTheta P b) [] M0 rR2 tU (startBody rR2) rF
      ⟨by simp [Store.regions], notin_M0_regions (by decide),
        by decide,
        by simp [funsRegions], hΘF⟩ (by open_region))⟩
    (e₁' := startBody rF) (by rw [ren_region]; rfl) ?_
  -- 2. D-LetLoc-Start, fresh atom `F`
  refine ns_cons ⟨Step.ctx .hole _ _ _ (startBody rF) _ _ _ _
    (BStep.letLocStart ΘF [] M0 aL5 rF tU (letBody aL5 rF) aF c0 hΘF_F hzeroU
      ⟨notin_M0_atoms (by decide),
        by decide,
        by simp [funsAtoms]⟩ (by open_atom))⟩
    (e₁' := letBody aF rF) (by rw [ren_atom]; rfl) ?_
  -- 3. D-DataConstructor `MkU` at `F^{RF}`, under `let q`
  refine ns_cons ⟨Step.ctx (.letC vq ⟨tU, Loc.root aF rF⟩ .hole _) _ _ _
    (.datacon kMkU (Loc.root aF rF) []) _ _ _ _
    (BStep.dataCon ΘF [] M1 kMkU (Loc.root aF rF) [] 0 (fun _ => none)
      ⟨[], [], tU, tU, c0, by simp [M1, Loc.root], rfl, hΘF_F, .nil _, .nil _, rfl⟩)⟩
    rfl ?_
  -- 4. D-Let-Val for `q` (which the body does not use)
  refine ns_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))⟩
    (e₁' := .datacon kMkU (Loc.root aL rR) [])
    (by simp [Ctx.fill, Expr.subst1, Expr.substV]) ?_
  -- 5. D-DataConstructor `MkU` at `L^R`
  exact ns_cons ⟨Step.ctx .hole _ _ _ (.datacon kMkU (Loc.root aL rR) []) _ _ _ _
    (BStep.dataCon ΘF S1 M1 kMkU (Loc.root aL rR) [] 0 (fun _ => none)
      ⟨[], [], tU, tU, c0, by simp [M1, M0, initM, Loc.root, aL, aF], rfl, hΘF_R, .nil _, .nil _,
        rfl⟩)⟩
    rfl (.zero _ _ _ _)

/-- The run, uncounted: derived from `run_steps`. -/
theorem run : MultiStep P.decls P.funs (programTheta P b) [] (initM b c0) P.main
    ΘF SFin M1 eFin :=
  run_steps.multi

/-- The final store: `MkU` at `RF.ε[0]` (the fresh region), then `MkU` at
`R.ε[0]`. -/
theorem final_store : SFin = [(⟨⟨rF, []⟩, 0⟩, kMkU), (⟨⟨rR, []⟩, 0⟩, kMkU)] := rfl

/-- `Θ`'s extension: the final `Θ` is `{R ↦ U, RF ↦ U}`, extends `Θ_{P;b}`,
and `RF ∉ dom Θ_{P;b}`. The bound region `R2` is in neither (it is not a
family of `B(P;b)`). -/
theorem final_theta : Theta.Ext (programTheta P b) ΘF ∧ programTheta P b rF = none ∧
    ∀ R τ, ΘF R = some τ ↔ (R = rF ∨ R = rR) ∧ τ = tU := by
  refine ⟨fun R τ h => ?_, hΘF, fun R τ => ΘF_iff⟩
  have := theta_iff.1 h
  exact ΘF_iff.2 ⟨.inr this.1, this.2⟩

theorem isCursor0 : IsCursor decls tU c0 :=
  .mk _ _ _ (fun _ => tU) (fun κ => by simpa using not_inFac κ) (by simp) (by simp)

/-- The traversal of `U` from the zero cursor at `RF.ε`: it reads `RF.ε[0]`. -/
def vwfLocal : VWF decls SFin ⟨rF, []⟩ c0 tU (.mk 1 fun _ => none) :=
  VWF.data ⟨rF, []⟩ 0 (fun _ => none) tU kMkU [] 0 0 (fun _ => c0)
    (fun j => j.elim0) (fun j => j.elim0) (fun _ => .mk 1 fun _ => none) isCursor0 ⟨0, rfl⟩
    inC_MkU rfl rfl rfl (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) rfl
    (fun k => k.elim0)

/-- The traversal of `U` from the zero cursor at `R.ε`: it reads `R.ε[0]`. -/
def vwfResult : VWF decls SFin ρ0 c0 tU (.mk 1 fun _ => none) :=
  VWF.data ρ0 0 (fun _ => none) tU kMkU [] 0 0 (fun _ => c0)
    (fun j => j.elim0) (fun j => j.elim0) (fun _ => .mk 1 fun _ => none) isCursor0 ⟨1, rfl⟩
    inC_MkU rfl rfl rfl (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) rfl
    (fun k => k.elim0)

theorem result_reads : Nonempty (VWF decls SFin ρ0 c0 tU (.mk 1 fun _ => none)) ∧
    Nonempty (VWF decls SFin ⟨rF, []⟩ c0 tU (.mk 1 fun _ => none)) := ⟨⟨vwfResult⟩, ⟨vwfLocal⟩⟩

theorem result_tags : vwfResult.reads = {⟨ρ0, 0⟩} ∧ Holds SFin ρ0 0 kMkU ∧
    vwfLocal.reads = {⟨⟨rF, []⟩, 0⟩} ∧ Holds SFin ⟨rF, []⟩ 0 kMkU := by
  refine ⟨?_, ⟨1, rfl⟩, ?_, ⟨0, rfl⟩⟩ <;> simp [vwfResult, vwfLocal, VWF.reads]

/-! ### Type safety, instantiated -/

theorem safe_initial : CfgWF P.decls P.funs (programTheta P b) b [] (initM b c0) P.main tU := by
  obtain ⟨A', N', U', ⟨Dp⟩⟩ := hprog
  exact (thm_type_safety hcons hdecl hsb Dp hzero (.refl _ _ _ _)).2.1

theorem safe_final : Theta.Ext (programTheta P b) ΘF ∧
    CfgWF P.decls P.funs ΘF b SFin M1 eFin tU ∧ eFin.IsVal := by
  obtain ⟨A', N', U', ⟨Dp⟩⟩ := hprog
  have h := thm_type_safety hcons hdecl hsb Dp hzero run
  exact ⟨h.1, h.2.1, trivial⟩

/-! ### The catalog's claims

Each theorem below states one claim of `mechanization/examples/programs/L08.claims.json` in the
shape `SoCal.Examples.Claim` gives its kind; `SoCal.Examples.Programs.Claims` (generated) checks it
against the claims file. Admission is `admitted` itself. -/

section claims

open SoCal.Exec

/-- Claim `L08.execution`: the run `run_steps` reaches `locval(L^R)` in exactly 5 steps; its final
store has two events in all, writes no address twice, has `MkU` at `R.ε[0]` as its only event at
`R`, and reads `MkU` from `R.ε` at the result datatype `U` (`vwfResult`): one final configuration.
The claim leaves the final `Θ` existential; that the other event is in the fresh region `RF`
(`final_store`) and that `Θ` ends as `ΘF` (`final_theta`) are facts of the witness `run_steps`, not
of the claim. -/
theorem claim_execution : Claim.ExecStepsStore P b 5 2
    [(⟨⟨rR, []⟩, 0⟩, kMkU)]
    (.node kMkU []) :=
  ⟨c0, hzero, _, _, _, run_steps, rfl, rfl, by decide, _, vwfResult, rfl⟩

/-- Claim `L08.type-safety`: `thm_type_safety` from the initial configuration (`safe_initial` and
`safe_final` are its instances at the first and last configurations of `run`). -/
theorem claim_type_safety : Claim.TypeSafety P b := Claim.TypeSafety.of_admitted admitted hzero

end claims

/-! ### Probe: a local region at a type other than the result's

`letregion R : τ in e` gives `R` the type `τ` in the body's `Θ`
(T-LetRegion, `Θ[R ↦ τ]`) and at run time (D-LetRegion, `Θ[R_f ↦ τ]`). Below, `Q τa` is L08 with the local region holding a `Nat`
(`Z`) instead of a `U`, under annotation `τa`.

T-LetRegion's annotation and result type are independent, and the
classification is: `Q τa` is typable iff `τa = Nat`. With `τa ≠ Nat` (in particular `τa = U`), the body's `Θ` has `R2 ↦ τa` and
T-LetLoc-Start's premise `Θ(R2) = Nat` (`hτ`) fails (`scratch_region_rejected`);
with `τa = Nat`, `Q Nat` is L17 and is admitted (`scratch_region_admitted`).

`R2` is not in `dom Θ_{Q τa;b}` (`thetaQ_R2`); T-LetRegion gives it the
annotation's type `τa` in the body's `Θ_{Q τa;b}[R2 ↦ τa]`, which is where
T-LetLoc-Start reads it. -/

namespace Probe

def tNat : Ty := ⟨1⟩
def kZ : Con := ⟨1⟩
def kS : Con := ⟨2⟩

def declsQ : Decls := [⟨tU, [(kMkU, [])]⟩, ⟨tNat, [(kZ, []), (kS, [tNat])]⟩]

/-- `letregion R2 : τa in letloc L5^R2 = start R2 : Nat in
let q : Nat@L5^R2 = Z L5^R2 [] in MkU L^R []`. -/
def mainQ (τa : Ty) : Expr :=
  .letregion rR2 τa (.letloc (Loc.root aL5 rR2) (.start rR2 tNat)
    (.letE vq ⟨tNat, Loc.root aL5 rR2⟩ (.datacon kZ (Loc.root aL5 rR2) [])
      (.datacon kMkU (Loc.root aL rR) [])))

def Q (τa : Ty) : Program := ⟨declsQ, [], mainQ τa⟩

/-- `B(Q τa;b)` is the bootstrap pair alone: it has no `letregion`
family. -/
theorem brelQ_iff {τa : Ty} {R : Region} {τ : Ty} :
    BRel (Q τa) b R τ ↔ R = rR ∧ τ = tU := by
  simp [BRel, Q, b]

/-- `R2 ∉ dom Θ_{Q τa;b}`: the annotation is not a family of `B(Q τa;b)`
(it types `R2` inside the body only, through T-LetRegion's
`Θ[R2 ↦ τa]`). -/
theorem thetaQ_R2 (τa : Ty) : programTheta (Q τa) b rR2 = none := by
  cases h : programTheta (Q τa) b rR2 with
  | none => rfl
  | some τ => exact absurd (brelQ_iff.1 (brel_of_programTheta h)).1 (by decide)

/-- With an annotation other than `Nat`, `Q τa` is untypable: T-LetLoc-Start's
premise `Θ(R2) = Nat` (`hτ`) fails, the body's `Θ` being `Θ_{Q τa;b}[R2 ↦ τa]`
(read through T-LetRegion's extension, not off `Θ_{Q τa;b}`). -/
theorem scratch_region_rejected (τa : Ty) (hτa : τa ≠ tNat) : ¬ Typable (Q τa) b := by
  intro h
  obtain ⟨τR, A', N', U', t, -, ⟨D⟩⟩ := h.main
  cases D with
  | tRegion _ _ _ _ _ _ _ _ _ _ _ _ _ hdom hfresh D hne hNR hUR =>
  cases D with
  | tStart _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA hτ hfresh' hN'' hres D =>
  simp only [Function.update_self, Option.some.injEq] at hτ
  exact hτa hτ

/-- With the annotation `U` (the result type), `Q U` is untypable, by
T-LetLoc-Start's premise `Θ(R2) = Nat` (the body's `Θ(R2)` is `U`). -/
theorem scratch_region_rejected_U : ¬ Typable (Q tU) b :=
  scratch_region_rejected tU (by decide)

/-- `Q Nat` is L17's program, with the same encoding. -/
theorem Q_nat_eq : Q tNat = L17.P ∧ b = L17.b := ⟨rfl, rfl⟩

/-- With the annotation `Nat` (a temporary region of another
datatype than the result `U`), `Q Nat` is admitted (L17's `admitted`). -/
theorem scratch_region_admitted : Admitted (Q tNat) b := by
  rw [Q_nat_eq.1, Q_nat_eq.2]; exact L17.admitted

/-- The probe's classification: `Q τa` is typable exactly when `τa = Nat`. -/
theorem scratch_region_typable_iff (τa : Ty) : Typable (Q τa) b ↔ τa = tNat := by
  constructor
  · intro h; by_contra hτa; exact scratch_region_rejected τa hτa h
  · rintro rfl; exact scratch_region_admitted.2.2.2

end Probe

end SoCal.Examples.Legal.L08
