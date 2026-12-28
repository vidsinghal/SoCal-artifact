/-
L17 (legal source program): a temporary region of another datatype than the
result.

Purpose. The main expression opens a local region `R2` annotated `Nat`, starts
it at `L5^{R2}` with `start R2 : Nat`, writes a `Z` there (bound to `q`,
unused), and returns a `MkU` written at the bootstrap location `L^R`. The
`letregion` annotation `Nat` differs from the result type `U`. The program is
admitted because T-LetRegion's annotation and result type are independent
(`HasType.tRegion` has no premise `t.ty = τ`); it is `L08.Probe.Q Nat`, see
`L08.Probe`. The annotation gives `R2` its type through the binder:
`R2 ∉ dom Θ_{P;b}` (`Θ_{P;b} = {R ↦ U}`; `B(P;b)` has no `letregion` family),
T-LetRegion reads
the body at `Θ_{P;b}[R2 ↦ Nat]` (`Θ2`), where T-LetLoc-Start's premise
`Θ(R2) = Nat` and T-DataConstructor for `Z` read it, and its conclusion masks
`R2` out of the output environments. At run time D-LetRegion extends `Θ` with
the fresh `RF ↦ Nat`.

Listing: generated on its page from `mechanization/examples/programs/L17.program.json`. The
program data (`decls`, `main`, `P`, `b`) are generated into `SoCal.Examples.Programs.L17`; the
templates `letBody` and `startBody` stay here, and `main_eq` ties them to the generated `main`.

Classification: legal source program. Proved: `Admitted P b`
(`admitted`; `L08.Probe.Q_nat_eq` checks that `P` is `L08.Probe.Q Nat`, and
`L08.Probe` reuses this proof); a five-step
run to `locval(L^R)`, whose first step extends `Θ` with the fresh region
`RF ↦ Nat` (`RF` = `rF`) and whose second binds the fresh atom `F^{RF}`
(`F` = `aF`) at the zero cursor of `Nat`; final store
`[(RF.ε[0], Z), (R.ε[0], MkU)]`; traversals reading `Z` back in `RF` (at
`Nat`) and `MkU` in `R` (at `U`); `thm_type_safety` at the initial and final
configurations.
-/
import SoCal.Examples.CommonSafety
import SoCal.Examples.ClaimShapes
import SoCal.Examples.Programs.L17

namespace SoCal.Examples.Legal.L17

open SoCal SoCal.Examples

/-- The fresh region D-LetRegion picks for `R2`. -/
def rF : Region := ⟨2⟩
/-- The fresh atom D-LetLoc-Start picks for `L5`. -/
def aF : Atom := ⟨6⟩
def ρ0 : Pos := ⟨rR, []⟩
def ρ2 : Pos := ⟨rR2, []⟩

/-- The body under the `letloc`, at a region `r` for `R2`. -/
def letBody (a : Atom) (r : Region) : Expr :=
  .letE vq ⟨tNat, Loc.root a r⟩ (.datacon kZ (Loc.root a r) []) (.datacon kMkU (Loc.root aL rR) [])

def startBody (r : Region) : Expr := .letloc (Loc.root aL5 r) (.start r tNat) (letBody aL5 r)

/-- The generated `main` is the template at `R2`. -/
theorem main_eq : main = .letregion rR2 tNat (startBody rR2) := rfl

def c0 : Cursor := .mk 0 fun _ => none

@[simp] theorem P_decls : P.decls = decls := rfl
@[simp] theorem P_funs : P.funs = [] := rfl
@[simp] theorem P_main : P.main = main := rfl
@[simp] theorem b_R : b.R = rR := rfl
@[simp] theorem b_L : b.L = aL := rfl
@[simp] theorem b_τ : b.τ = tU := rfl

/-! ### Datatype facts -/

theorem inCtors_iff (τ : Ty) (K : Con) (τs : List Ty) :
    InCtors decls τ K τs ↔ (τ = tU ∧ K = kMkU ∧ τs = []) ∨
      (τ = tNat ∧ ((K = kZ ∧ τs = []) ∨ (K = kS ∧ τs = [tNat]))) := by
  simp only [InCtors, decls, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> simp_all
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) <;> simp [tU, tNat]

theorem inC_MkU : InCtors decls tU kMkU [] := (inCtors_iff _ _ _).2 (.inl ⟨rfl, rfl, rfl⟩)
theorem inC_Z : InCtors decls tNat kZ [] := (inCtors_iff _ _ _).2 (.inr ⟨rfl, .inl ⟨rfl, rfl⟩⟩)

@[simp] theorem nf_MkU : numFactored [] tU = 0 := rfl
@[simp] theorem nf_Z : numFactored [] tNat = 0 := rfl

/-- No datatype of `decls` has a factored field: `U`'s constructor has no
field, and `Nat`'s one field is self-recursive. -/
theorem not_inFac (τ : Ty) (κ : Key) : ¬ InFac decls τ κ := by
  rintro ⟨τs, τj, hK, -, hj, hne⟩
  rw [inCtors_iff] at hK
  rcases hK with ⟨-, -, rfl⟩ | ⟨rfl, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
  · simp at hj
  · simp at hj
  · exact hne (List.mem_singleton.1 (List.mem_of_getElem? hj))

theorem pathOf_iff (τ : Ty) (π : Path) : PathOf decls τ π ↔ π = [] := by
  constructor
  · rintro (_ | ⟨_, _, _, _, h, _, _⟩)
    · rfl
    · exact absurd h (not_inFac _ _)
  · rintro rfl; exact .nil _

theorem typeAt_iff {τR : Ty} {π : Path} {τ : Ty} : TypeAt decls τR π τ ↔ π = [] ∧ τ = τR := by
  constructor
  · rintro (_ | ⟨_, _, _, _, _, h, _, _⟩)
    · exact ⟨rfl, rfl⟩
    · exact absurd h (not_inFac _ _)
  · rintro ⟨rfl, rfl⟩; exact .nil _

theorem wfDecl : WfDecl decls where
  names_unique := by decide
  complete := by
    intro d hd K τs hK τ' hτ'
    simp [decls] at hd
    rcases hd with rfl | rfl
    · simp at hK; obtain ⟨-, rfl⟩ := hK; simp at hτ'
    · simp at hK
      rcases hK with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · simp at hτ'
      · simp at hτ'; subst hτ'; exact ⟨_, List.mem_of_mem_tail (List.mem_singleton_self _), rfl⟩
  ordered := by
    intro d hd K τs hK
    simp [decls] at hd
    rcases hd with rfl | rfl
    · simp at hK; obtain ⟨-, rfl⟩ := hK
      exact ⟨0, le_rfl, fun j hj => absurd hj (Nat.not_lt_zero _), fun j _ h => absurd h (by simp)⟩
    · simp at hK
      refine ⟨0, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
      rcases hK with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · intro j _ h; simp at h
      · intro j _ h; simp at h; subst h; rfl
  acyclic := by
    intro τ h
    have : ∀ a c, Packs decls a c → False := by
      rintro a c ⟨K, τs, hK, hc, hne⟩
      rw [inCtors_iff] at hK
      rcases hK with ⟨-, -, rfl⟩ | ⟨rfl, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
      · simp at hc
      · simp at hc
      · exact hne (List.mem_singleton.1 hc)
    cases h with
    | single h => exact this _ _ h
    | tail _ h => exact this _ _ h
  inhabited := by
    intro d hd; simp [decls] at hd; rcases hd with rfl | rfl <;> simp

/-! ### The source hypotheses -/

/-- `B(P;b)` is the bootstrap pair alone: `B(P;b)` has no `letregion`
family. -/
theorem brel_iff {R : Region} {τ : Ty} : BRel P b R τ ↔ R = rR ∧ τ = tU := by
  simp [BRel, P, b]

theorem hcons : ConsistentAnnotations P b := by
  intro R τ₁ τ₂ h₁ h₂
  rw [(brel_iff.1 h₁).2, (brel_iff.1 h₂).2]

/-- `Θ_{P;b} = {R ↦ U}`. The local region `R2` is not in `dom Θ_{P;b}`
(T-LetRegion reads the body at `Θ_{P;b}[R2 ↦ Nat]`, `Θ2`). -/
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

/-- `Θ` inside the `letregion`: `Θ_{P;b}[R2 ↦ Nat]`, the annotation's type. -/
noncomputable abbrev Θ2 : Theta := Function.update (programTheta P b) rR2 (some tNat)

theorem theta2_iff {R : Region} {τ : Ty} :
    Θ2 R = some τ ↔ (R = rR2 ∧ τ = tNat) ∨ (R = rR ∧ τ = tU) := by
  by_cases h : R = rR2
  · subst h; simp [Θ2, eq_comm, rR, rR2]
  · simp [Θ2, theta_iff, h]

/-- `R2 ↦ Nat` holds in the body's `Θ2`, not in `Θ_{P;b}`. -/
theorem hΘ2 : Θ2 rR2 = some tNat := theta2_iff.2 (.inl ⟨rfl, rfl⟩)

theorem hΘ2R : Θ2 rR = some tU := theta2_iff.2 (.inr ⟨rfl, rfl⟩)

theorem hdecl : DeclaredAnnotations P b := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [P, main, Expr.letregions]
    exact ⟨_, List.mem_of_mem_tail (List.mem_singleton_self _), rfl⟩
  · simp [P, main, Expr.starts, LocExpr.starts]
    exact ⟨_, List.mem_of_mem_tail (List.mem_singleton_self _), rfl⟩
  · simp [P]
  · exact ⟨_, List.mem_cons_self .., rfl⟩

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
  simp only [RegPath, theta_iff, pathOf_iff]
  constructor
  · rintro ⟨τ, ⟨rfl, -⟩, rfl⟩; simp
  · rintro ⟨rfl, rfl⟩; exact ⟨tU, ⟨rfl, rfl⟩, rfl⟩

theorem regPath2_iff {R : Region} {π : Path} :
    RegPath decls Θ2 R π ↔ (R = rR2 ∨ R = rR) ∧ π = [] := by
  simp only [RegPath, theta2_iff, pathOf_iff]
  constructor
  · rintro ⟨τ, (⟨rfl, -⟩ | ⟨rfl, -⟩), rfl⟩ <;> simp
  · rintro ⟨rfl | rfl, rfl⟩
    · exact ⟨tNat, .inl ⟨rfl, rfl⟩, rfl⟩
    · exact ⟨tU, .inr ⟨rfl, rfl⟩, rfl⟩

/-- At `Θ_{P;b}` only `R` has descendants; at `Θ2` both `R2` and `R` do
(`inDesc2_iff`). -/
theorem inDesc_iff {R : Region} {π π' : Path} :
    InDesc decls (programTheta P b) R π π' ↔ R = rR ∧ π = [] ∧ π' = [] := by
  constructor
  · rintro ⟨τR, τp, πc, h1, h2, h3, rfl⟩
    obtain ⟨rfl, rfl⟩ := typeAt_iff.1 h2
    obtain rfl := (pathOf_iff _ _).1 h3
    obtain ⟨rfl, -⟩ := theta_iff.1 h1; simp
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨tU, tU, [], hΘ, .nil _, .nil _, rfl⟩

theorem inDesc2_iff {R : Region} {π π' : Path} :
    InDesc decls Θ2 R π π' ↔ (R = rR2 ∨ R = rR) ∧ π = [] ∧ π' = [] := by
  constructor
  · rintro ⟨τR, τp, πc, h1, h2, h3, rfl⟩
    obtain ⟨rfl, rfl⟩ := typeAt_iff.1 h2
    obtain rfl := (pathOf_iff _ _).1 h3
    rcases theta2_iff.1 h1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  · rintro ⟨rfl | rfl, rfl, rfl⟩
    · exact ⟨tNat, tNat, [], hΘ2, .nil _, .nil _, rfl⟩
    · exact ⟨tU, tU, [], hΘ2R, .nil _, .nil _, rfl⟩

theorem hzero : IsZeroCursor P.decls b.τ c0 :=
  .mk _ _ (fun _ => tU) (fun κ => by simpa using not_inFac tU κ : ∀ κ, _ ↔ InFac decls tU κ)
    (by simp) (by simp)

/-- The zero cursor of `Nat`, which D-LetLoc-Start binds `F^{RF}` to. -/
theorem hzeroNat : IsZeroCursor decls tNat c0 :=
  .mk _ _ (fun _ => tNat) (fun κ => by simpa using not_inFac tNat κ : ∀ κ, _ ↔ InFac decls tNat κ)
    (by simp) (by simp)

attribute [local simp] regPath_iff inDesc_iff regPath_update inDesc_update typeAt_iff pathOf_iff
  hΘ

local macro "wsimp" : tactic => `(tactic| simp [ρ0, ρ2, Loc.root, rootFamily, bootA, constFam,
  famDescUpdate, AEnv.set, AEnv.start, AEnv.insertUnstarted, AEnv.remove, Function.update_apply,
  InFieldLinks, LocExpr.IsAdvField, aL, aL5, rR, rR2, Loc.mk.injEq, Pos.mk.injEq, AtomFreshEnvs,
  RegionFreshEnvs, TEnv.atoms, TEnv.regions, LocSet.atoms, LocSet.regions, CEnv.atoms,
  CEnv.regions, AEnv.atoms, AEnv.regionsOcc, locAtoms, locRegions, LocExpr.locs,
  LocExpr.bareRegions, AObs])

/-! ### The T-Program derivation -/

/-- `A` inside the `letloc`: `{R ↦ F_L, R2 ↦ F_{L5}}` (the latter at `Θ2`). -/
noncomputable def A1 : AEnv :=
  ((bootA decls (programTheta P b) rR aL).insertUnstarted rR2).start decls Θ2 rR2 aL5

/-- The allocation environment after the `letloc` and before the `let`, with
the family at `R` still the bootstrap's. -/
theorem A1_R : A1 rR = some (.started (constFam decls (programTheta P b) rR aL)) := by
  simp [A1, AEnv.start, AEnv.insertUnstarted, bootA, rR, rR2]

theorem A1_R2 : A1 rR2 = some (.started (constFam decls Θ2 rR2 aL5)) := by
  simp [A1, AEnv.start]

/-- The T-Program derivation. Its T-LetRegion node has annotation `Nat` and
result `U@L^R`; no premise relates the two. The body is typed at
`Θ2 = Θ_{P;b}[R2 ↦ Nat]`; the conclusion masks `R2`. -/
theorem hprog : ∃ A' N' U', Nonempty
    (ProgType (programTheta P b) P b.R b.L A' N' U' ⟨tU, Loc.root aL rR⟩) := by
  refine ⟨_, _, _, ⟨ProgType.tProg _ _ _ _ tU wfDecl (fun i => absurd i.2 (by simp))
    List.nodup_nil ⟨by simp, by simp [main, Expr.locvals]⟩ hΘ
    (HasType.tRegion _ _ _ _ _ _ _ _ _ rR2 tNat _ ⟨tU, Loc.root aL rR⟩ hΘ2_none ?hfreshR
      (HasType.tStart _ _ _ _ _ _ _ _ _ aL5 rR2 tNat _ _ ?hAphi hΘ2 ?hfreshL ?hN'' (by wsimp)
        (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vq tNat (Loc.root aL5 rR2) _ _ _
          (HasType.tData _ _ _ _ _ _ kZ aL5 ρ2 [] tNat tNat [] (fun _ => aL5) (fun _ => aL5)
            (constFam decls Θ2 rR2 aL5)
            inC_Z hΘ2 (.nil _) rfl rfl
            (fun j h1 h2 => absurd h2 (by simp; omega))
            (fun h => absurd h (by simp))
            (fun k h1 h2 => absurd h2 (by simp; omega))
            (by wsimp) (by wsimp)
            (fun j h1 h2 => absurd h2 (by simp; omega))
            (fun π' h hne => absurd ((pathOf_iff _ _).1 h) hne)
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
            (fun π' h hne => absurd ((pathOf_iff _ _).1 h) hne)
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

/-- `P` is admitted: consistent and declared annotations, global binder
uniqueness and scope discipline, and a T-Program derivation. -/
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

/-- `Θ` after D-LetRegion: `Θ_{P;b}` extended with the fresh `RF ↦ Nat` (the
annotation's datatype). -/
noncomputable def ΘF : Theta := Function.update (programTheta P b) rF (some tNat)

def M0 : MEnv := initM b c0
/-- After D-LetLoc-Start: `{L^R ↦ ⟨0⟩, F^{RF} ↦ ⟨0⟩}`. -/
def M1 : MEnv := Function.update M0 (Loc.root aF rF) (some c0)

def S1 : Store := [(⟨⟨rF, []⟩, 0⟩, kZ)]
def SFin : Store := [(⟨⟨rF, []⟩, 0⟩, kZ), (⟨ρ0, 0⟩, kMkU)]
def eFin : Expr := .val (.locval (Loc.root aL rR))

/-- `R2` is not in `dom Θ_{P;b}`, so not in `dom ΘF`. -/
theorem ΘF_iff {R : Region} {τ : Ty} :
    ΘF R = some τ ↔ (R = rF ∧ τ = tNat) ∨ (R = rR ∧ τ = tU) := by
  unfold ΘF
  by_cases h : R = rF
  · subst h; simp [eq_comm, rF, rR]
  · simp [theta_iff, h]

theorem hΘF_F : ΘF rF = some tNat := ΘF_iff.2 (.inl ⟨rfl, rfl⟩)
theorem hΘF_R : ΘF rR = some tU := ΘF_iff.2 (.inr ⟨rfl, rfl⟩)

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

/-- The run, in exactly 5 steps (D-LetRegion, D-LetLoc-Start, D-DataConstructor, D-Let-Val,
D-DataConstructor). -/
theorem run_steps : SoCal.Exec.NSteps P.decls P.funs 5 (programTheta P b) [] (initM b c0) P.main
    ΘF SFin M1 eFin := by
  -- 1. D-LetRegion, fresh region `RF`, `Θ` extended with `RF ↦ Nat`
  refine ns_cons ⟨Step.ctx .hole _ _ _ main _ _ _ _
    (BStep.letRegion (programTheta P b) [] M0 rR2 tNat (startBody rR2) rF
      ⟨by simp [Store.regions], notin_M0_regions (by decide),
        by decide,
        by simp [funsRegions], hΘF⟩ (by open_region))⟩
    (e₁' := startBody rF) (by rw [ren_region]; rfl) ?_
  -- 2. D-LetLoc-Start at `Nat`, fresh atom `F`, zero cursor of `Nat`
  refine ns_cons ⟨Step.ctx .hole _ _ _ (startBody rF) _ _ _ _
    (BStep.letLocStart ΘF [] M0 aL5 rF tNat (letBody aL5 rF) aF c0 hΘF_F hzeroNat
      ⟨notin_M0_atoms (by decide),
        by decide,
        by simp [funsAtoms]⟩ (by open_atom))⟩
    (e₁' := letBody aF rF) (by rw [ren_atom]; rfl) ?_
  -- 3. D-DataConstructor `Z` at `F^{RF}`, under `let q`
  refine ns_cons ⟨Step.ctx (.letC vq ⟨tNat, Loc.root aF rF⟩ .hole _) _ _ _
    (.datacon kZ (Loc.root aF rF) []) _ _ _ _
    (BStep.dataCon ΘF [] M1 kZ (Loc.root aF rF) [] 0 (fun _ => none)
      ⟨[], [], tNat, tNat, c0, by simp [M1, Loc.root], rfl, hΘF_F, .nil _, .nil _, rfl⟩)⟩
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

/-- The final store: `Z` at `RF.ε[0]` (the fresh `Nat` region), then `MkU` at
`R.ε[0]`. -/
theorem final_store : SFin = [(⟨⟨rF, []⟩, 0⟩, kZ), (⟨⟨rR, []⟩, 0⟩, kMkU)] := rfl

/-- `Θ`'s extension: the final `Θ` is `{R ↦ U, RF ↦ Nat}`, extends
`Θ_{P;b}`, and `RF ∉ dom Θ_{P;b}`. The bound region `R2` is in neither (it
is not a family of `B(P;b)`). -/
theorem final_theta : Theta.Ext (programTheta P b) ΘF ∧ programTheta P b rF = none ∧
    ∀ R τ, ΘF R = some τ ↔ (R = rF ∧ τ = tNat) ∨ (R = rR ∧ τ = tU) := by
  refine ⟨fun R τ h => ?_, hΘF, fun R τ => ΘF_iff⟩
  exact ΘF_iff.2 (.inr (theta_iff.1 h))

theorem isCursor0U : IsCursor decls tU c0 :=
  .mk _ _ _ (fun _ => tU) (fun κ => by simpa using not_inFac tU κ) (by simp) (by simp)

theorem isCursor0Nat : IsCursor decls tNat c0 :=
  .mk _ _ _ (fun _ => tNat) (fun κ => by simpa using not_inFac tNat κ) (by simp) (by simp)

/-- The traversal of `Nat` from the zero cursor at `RF.ε`: it reads `Z` at
`RF.ε[0]`. -/
def vwfLocal : VWF decls SFin ⟨rF, []⟩ c0 tNat (.mk 1 fun _ => none) :=
  VWF.data ⟨rF, []⟩ 0 (fun _ => none) tNat kZ [] 0 0 (fun _ => c0)
    (fun j => j.elim0) (fun j => j.elim0) (fun _ => .mk 1 fun _ => none) isCursor0Nat ⟨0, rfl⟩
    inC_Z rfl rfl rfl (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) rfl
    (fun k => k.elim0)

/-- The traversal of `U` from the zero cursor at `R.ε`: it reads `MkU` at
`R.ε[0]`. -/
def vwfResult : VWF decls SFin ρ0 c0 tU (.mk 1 fun _ => none) :=
  VWF.data ρ0 0 (fun _ => none) tU kMkU [] 0 0 (fun _ => c0)
    (fun j => j.elim0) (fun j => j.elim0) (fun _ => .mk 1 fun _ => none) isCursor0U ⟨1, rfl⟩
    inC_MkU rfl rfl rfl (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) rfl
    (fun k => k.elim0)

theorem result_reads : Nonempty (VWF decls SFin ρ0 c0 tU (.mk 1 fun _ => none)) ∧
    Nonempty (VWF decls SFin ⟨rF, []⟩ c0 tNat (.mk 1 fun _ => none)) :=
  ⟨⟨vwfResult⟩, ⟨vwfLocal⟩⟩

theorem result_tags : vwfResult.reads = {⟨ρ0, 0⟩} ∧ Holds SFin ρ0 0 kMkU ∧
    vwfLocal.reads = {⟨⟨rF, []⟩, 0⟩} ∧ Holds SFin ⟨rF, []⟩ 0 kZ := by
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

Each theorem below states one claim of `mechanization/examples/programs/L17.claims.json` in the
shape `SoCal.Examples.Claim` gives its kind; `SoCal.Examples.Programs.Claims` (generated) checks it
against the claims file. Admission is `admitted` itself. -/

section claims

open SoCal.Exec

/-- Claim `L17.execution`: the run `run_steps` reaches `locval(L^R)` in exactly 5 steps; its final
store has two events in all, writes no address twice, has `MkU` at `R.ε[0]` as its only event at
`R`, and reads `MkU` from `R.ε` at the result datatype `U` (`vwfResult`): one final configuration.
The claim leaves the final `Θ` existential; that the other event is in the fresh region `RF`
(`final_store`) and that `Θ` ends as `ΘF` (`final_theta`) are facts of the witness `run_steps`, not
of the claim. -/
theorem claim_execution : Claim.ExecStepsStore P b 5 2
    [(⟨⟨rR, []⟩, 0⟩, kMkU)]
    (.node kMkU []) :=
  ⟨c0, hzero, _, _, _, run_steps, rfl, rfl, by decide, _, vwfResult, rfl⟩

/-- Claim `L17.type-safety`: `thm_type_safety` from the initial configuration (`safe_initial` and
`safe_final` are its instances at the first and last configurations of `run`). -/
theorem claim_type_safety : Claim.TypeSafety P b := Claim.TypeSafety.of_admitted admitted hzero

end claims

end SoCal.Examples.Legal.L17
