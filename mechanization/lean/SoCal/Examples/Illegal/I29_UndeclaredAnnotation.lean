/-
I29 (illegal: `¬ DeclaredAnnotations`): an undeclared type in a region
annotation.

Purpose. def:declared-annotations asks that every type written in a
`letregion R : τ`, a `(start R : τ)`, a function scheme, and the bootstrap
`τ_b` be declared. The file has two programs.

`P`: the main expression opens `letregion R2 : Foo`, and `Foo` is declared
nowhere. `¬ DeclaredAnnotations P b` (item 1, the `letregion` annotations).
`P` is typable (`typable`): T-LetRegion's annotation and result type are
independent (the body `MkU L^R []` has type `U ≠ Foo`), no premise of the
typing judgment asks an annotation to be declared, and nothing in `P` reads
`R2 ↦ Foo` (`R2 ∉ dom Θ_{P;b}`; T-LetRegion types the body at
`Θ_{P;b}[R2 ↦ Foo]`). `ConsistentAnnotations` and `SinglyBound` hold, so `P`
is rejected by `DeclaredAnnotations` alone (`only_declared`), through the
`letregion` item. So a typable program can violate the `letregion` item alone:
`P` is the witness of
`SoCal.Examples.Findings.DeclaredLetregion.letregion_item_independent`.

`Ps`: to isolate the hypothesis, the undeclared type is written in a function
scheme instead, `f : forall L1^R1, L0^R0. Foo@L1^R1 -> U@L0^R0`, whose body
ignores its parameter. `Ps` is typable (`typable_s`), consistent
(`hcons_s`) and singly bound (`hsb_s`), and `¬ DeclaredAnnotations Ps b`
(item 3). So `DeclaredAnnotations` is the only condition of `Admitted` it
fails (`only_declared_s`). The hypothesis is not idle: `thm_type_safety`'s
conclusion fails for `Ps` already at the initial configuration. No `τ` makes
`⟨Θ_{Ps;b}; ε; {L^R ↦ c₀}; e⟩` well formed (`initial_not_wf_s`), because
def:region-environment-adequacy (declaredness) asks every region of the
declarations' schemes (`AdeqScope.compRegions`), here `R1` with
`Θ(R1) = Foo`, to have a declared type.

Listing: generated on its page from `mechanization/examples/programs/I29.P.program.json` and `I29.Ps.program.json` (one per variant) (types `U` = `tU`, `Foo` = `tFoo` (undeclared); constructor `MkU` =
`kMkU`; function `f` = `vf`; variable `x` = `vx`; atoms `L` = `aL`, `L0` =
`aL0`, `L1` = `aL1`; regions `R` = `rR`, `R0` = `rR0`, `R1` = `rR1`, `R2` =
`rR2`). The program data are generated into `SoCal.Examples.Programs.I29_P` and `I29_Ps`.

Classification: illegal, `¬ DeclaredAnnotations P b` (item 1) with
`ConsistentAnnotations`, `SinglyBound` and `Typable P b` proved;
`¬ DeclaredAnnotations Ps b` (item 3) with
`ConsistentAnnotations`, `SinglyBound` and `Typable Ps b` proved, and
`∀ τ, ¬ CfgWF` at `Ps`'s initial configuration.
-/
import SoCal.Examples.Common
import SoCal.Examples.ClaimShapes
import SoCal.Examples.Programs.I29_P
import SoCal.Examples.Programs.I29_Ps

namespace SoCal.Examples.Illegal.I29

open SoCal SoCal.Examples

def ρ0 : Pos := ⟨rR, []⟩

@[simp] theorem b_R : b.R = rR := rfl
@[simp] theorem b_L : b.L = aL := rfl
@[simp] theorem b_τ : b.τ = tU := rfl

theorem foo_undeclared : ¬ ∃ d ∈ decls, d.name = tFoo := by
  simp [decls, tU, tFoo]

theorem inCtors_iff (τ : Ty) (K : Con) (τs : List Ty) :
    InCtors decls τ K τs ↔ τ = tU ∧ K = kMkU ∧ τs = [] := by
  simp [InCtors, decls, eq_comm, and_comm, and_left_comm]

/-! ### Program `P`: `letregion R2 : Foo` -/

theorem rejected : ¬ DeclaredAnnotations P b := fun h =>
  foo_undeclared (h.1 (rR2, tFoo) (by simp [P, main, Expr.letregions]))

theorem hcons : ConsistentAnnotations P b := by
  intro R τ₁ τ₂ h₁ h₂
  simp [BRel, P, b] at h₁ h₂
  rw [h₁.2, h₂.2]

theorem hsb : SinglyBound P.main P.funs b.L b.R := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro ab hab; simp [P, main, Expr.atomBinders] at hab
  · intro rb hrb
    simp [P, main, Expr.regionBinders] at hrb; subst hrb
    decide
  · intro i hi; simp [P] at hi

/-! ### Program `Ps`: `Foo` in a function scheme -/

@[simp] theorem Ps_decls : Ps.decls = decls := rfl
@[simp] theorem Ps_funs : Ps.funs = [fd] := rfl
@[simp] theorem Ps_main : Ps.main = mainS := rfl

theorem rejected_s : ¬ DeclaredAnnotations Ps b := fun h =>
  foo_undeclared ((h.2.2.1 fd (by simp)).1 ⟨tFoo, Loc.root aL1 rR1⟩ (by simp [fd, scheme]))

theorem brel_s_iff {R : Region} {τ : Ty} :
    BRel Ps b R τ ↔ (R = rR0 ∧ τ = tU) ∨ (R = rR1 ∧ τ = tFoo) ∨ (R = rR ∧ τ = tU) := by
  simp [BRel, Ps, mainS, fd, scheme, b, Expr.letregions, Loc.root, eq_comm]

theorem hcons_s : ConsistentAnnotations Ps b := by
  intro R τ₁ τ₂ h₁ h₂
  rcases brel_s_iff.1 h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases brel_s_iff.1 h₂ with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
    first | rfl | exact absurd h (by decide)

theorem hsb_s : SinglyBound Ps.main Ps.funs b.L b.R := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro ab hab; simp [mainS, Expr.atomBinders] at hab
  · intro rb hrb; simp [mainS, Expr.regionBinders] at hrb
  · intro i hi
    simp at hi; subst hi
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha
      simp [FunDecl.boundAtoms, fd, scheme, Expr.atomBinders] at ha
      refine ⟨?_, fun j hj hne => absurd (by simpa using hj) hne⟩
      rcases ha with rfl | rfl <;> decide
    · intro r hr
      simp [FunDecl.boundRegions, fd, scheme, Expr.regionBinders] at hr
      refine ⟨?_, fun j hj hne => absurd (by simpa using hj) hne⟩
      rcases hr with rfl | rfl <;> decide
    · intro ab hab; simp [fd, Expr.atomBinders] at hab
    · intro rb hrb; simp [fd, Expr.regionBinders] at hrb

/-! #### Datatype facts and `Θ_{Ps;b}` -/

theorem not_inFac (τ : Ty) (κ : Key) : ¬ InFac decls τ κ := by
  rintro ⟨τs, τj, hK, -, hj, -⟩
  obtain ⟨-, -, rfl⟩ := (inCtors_iff _ _ _).1 hK
  simp at hj

theorem pathOf_iff (τ : Ty) (π : Path) : PathOf decls τ π ↔ π = [] := by
  constructor
  · rintro (_ | ⟨_, _, _, _, h, _, _⟩)
    · rfl
    · exact absurd h (not_inFac _ _)
  · rintro rfl; exact .nil _

theorem typeAt_iff {τ : Ty} {π : Path} {τ' : Ty} : TypeAt decls τ π τ' ↔ π = [] ∧ τ' = τ := by
  constructor
  · rintro (_ | ⟨_, _, _, _, _, h, _, _⟩)
    · exact ⟨rfl, rfl⟩
    · exact absurd h (not_inFac _ _)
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
      obtain ⟨-, -, rfl⟩ := (inCtors_iff _ _ _).1 hK
      simp at hc
    cases h with
    | single h => exact this _ _ h
    | tail _ h => exact this _ _ h
  inhabited := by
    intro d hd; simp [decls] at hd; subst hd; simp

theorem inC_MkU : InCtors decls tU kMkU [] := (inCtors_iff _ _ _).2 ⟨rfl, rfl, rfl⟩

@[simp] theorem nf_MkU : numFactored [] tU = 0 := rfl

theorem theta_s_iff {R : Region} {τ : Ty} :
    programTheta Ps b R = some τ ↔ (R = rR0 ∧ τ = tU) ∨ (R = rR1 ∧ τ = tFoo) ∨ (R = rR ∧ τ = tU) :=
  ⟨fun h => brel_s_iff.1 (brel_of_programTheta h), fun h => programTheta_of hcons_s (brel_s_iff.2 h)⟩

theorem hΘ : programTheta Ps b rR = some tU := theta_s_iff.2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
theorem hΘ0 : programTheta Ps b rR0 = some tU := theta_s_iff.2 (Or.inl ⟨rfl, rfl⟩)
theorem hΘ1 : programTheta Ps b rR1 = some tFoo := theta_s_iff.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))

theorem theta_isSome_iff {R : Region} : (∃ τ, programTheta Ps b R = some τ) ↔
    R = rR0 ∨ R = rR1 ∨ R = rR := by
  simp only [theta_s_iff]
  constructor
  · rintro ⟨τ, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩ <;> simp [h]
  · rintro (rfl | rfl | rfl)
    · exact ⟨_, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨_, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

theorem regPath_iff {R : Region} {π : Path} :
    RegPath decls (programTheta Ps b) R π ↔ (R = rR0 ∨ R = rR1 ∨ R = rR) ∧ π = [] := by
  rw [← theta_isSome_iff]
  simp only [RegPath, pathOf_iff]
  constructor
  · rintro ⟨τ, h, rfl⟩; exact ⟨⟨τ, h⟩, rfl⟩
  · rintro ⟨⟨τ, h⟩, rfl⟩; exact ⟨τ, h, rfl⟩

theorem inDesc_iff {R : Region} {π π' : Path} :
    InDesc decls (programTheta Ps b) R π π' ↔ (R = rR0 ∨ R = rR1 ∨ R = rR) ∧ π = [] ∧ π' = [] := by
  rw [← theta_isSome_iff]
  constructor
  · rintro ⟨τR, τp, πc, h1, h2, h3, rfl⟩
    obtain ⟨rfl, rfl⟩ := typeAt_iff.1 h2
    obtain rfl := (pathOf_iff _ _).1 h3
    exact ⟨⟨_, h1⟩, rfl, rfl⟩
  · rintro ⟨⟨τ, h⟩, rfl, rfl⟩
    exact ⟨τ, τ, [], h, .nil _, .nil _, rfl⟩

attribute [local simp] regPath_iff inDesc_iff pathOf_iff hΘ hΘ0

local macro "wsimp" : tactic => `(tactic| simp [ρ0, Loc.root, rootFamily, bootA, constFam,
  famDescUpdate, AEnv.set, Function.update_apply, InFieldLinks, LocExpr.IsAdvField, aL, aL0,
  rR, rR0, Loc.mk.injEq, Pos.mk.injEq, AObs, fd, scheme])

/-! #### The T-Program derivation for `Ps` -/

theorem bootA_fdu :
    AEnv.set (bootA decls (programTheta Ps b) rR0 aL0) rR0
      (.started (famDescUpdate decls (programTheta Ps b)
        (constFam decls (programTheta Ps b) rR0 aL0) rR0 [] aL0)) =
    bootA decls (programTheta Ps b) rR0 aL0 := by
  funext R
  by_cases h : R = rR0
  · subst h
    simp only [AEnv.set, Function.update_self, bootA, ite_true]
    congr 2
    funext π
    simp [famDescUpdate, constFam]
  · simp [AEnv.set, bootA, h]

noncomputable def bodyDeriv : Σ' (N' U' : LocSet), HasType Ps.decls Ps.funs (programTheta Ps b)
    ⟨paramEnv fd.params fd.scheme.args,
      {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2},
      fun _ => none,
      bootA Ps.decls (programTheta Ps b) fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom,
      rootFamily Ps.decls (programTheta Ps b) fd.scheme.res.loc.atom fd.scheme.res.loc.pos.region,
      ∅,
      AEnv.set (bootA decls (programTheta Ps b) rR0 aL0) rR0
        (.started (famDescUpdate decls (programTheta Ps b)
          (constFam decls (programTheta Ps b) rR0 aL0) rR0 [] aL0)),
      N', U', fd.body, fd.scheme.res⟩ :=
  ⟨_, _, HasType.tData _ _ _ _ _ _ kMkU aL0 ⟨rR0, []⟩ [] tU tU [] (fun _ => aL0) (fun _ => aL0)
    (constFam decls (programTheta Ps b) rR0 aL0)
    inC_MkU hΘ0 (.nil _) rfl rfl
    (fun j h1 h2 => absurd h2 (by simp; omega))
    (fun h => absurd h (by simp))
    (fun k h1 h2 => absurd h2 (by simp; omega))
    (by wsimp) (by simp [InFieldLinks])
    (fun j h1 h2 => absurd h2 (by simp; omega))
    (fun π' h hne => absurd ((pathOf_iff _ _).1 h) hne)
    ⟨fun h => absurd h (by simp), fun _ => ⟨by wsimp, by wsimp⟩⟩
    (fun j h1 h2 => absurd h2 (by simp; omega))
    (fun t ht => absurd ht (by simp))
    (by wsimp)
    (fun j => absurd j.2 (by simp))
    (fun t => absurd t.2 (by simp))⟩

def castA' {DD : Decls} {FD : List FunDecl} {Θ : Theta} {Γ : TEnv} {Sg : LocSet} {C : CEnv}
    {A A₁ A₂ : AEnv} {N U N' U' : LocSet} {e : Expr} {t : LTy} (h : A₁ = A₂)
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A₁, N', U', e, t⟩) :
    HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A₂, N', U', e, t⟩ := h ▸ D

noncomputable def funOk : FunOk Ps.decls Ps.funs (programTheta Ps b) fd :=
  FunOk.tFun fd bodyDeriv.1 bodyDeriv.2.1
    ⟨rfl, rfl, fun i hi _ _ => by
      rcases i with _ | i
      · rfl
      · exact absurd hi (by show ¬ (i + 1 < 1); omega), fun _ => rfl⟩
    (by decide) (by decide)
    (castA' bootA_fdu bodyDeriv.2.2)
    (by ext ⟨a, r, p⟩; simp [bodyDeriv, rootFamily, fd, scheme, Loc.root])
    (by ext ⟨a, r, p⟩; simp [bodyDeriv, fd, scheme, Loc.root])
    ⟨_, by first | exact hΘ0 | exact hΘ | exact hΘ1 | exact hΘ3 | exact hΘ3'⟩

theorem hprog_s : ∃ A' N' U', Nonempty
    (ProgType (programTheta Ps b) Ps b.R b.L A' N' U' ⟨tU, Loc.root aL rR⟩) := by
  refine ⟨_, _, _, ⟨ProgType.tProg _ _ _ _ tU wfDecl
    (fun i => match i with | ⟨0, _⟩ => funOk | ⟨n + 1, h⟩ => absurd h (by simp)) (by simp)
    ⟨by simp [fd, Expr.locvals], by simp [mainS, Expr.locvals]⟩ hΘ
    (HasType.tData _ _ _ _ _ _ kMkU aL ρ0 [] tU tU [] (fun _ => aL) (fun _ => aL)
      (constFam Ps.decls (programTheta Ps b) rR aL)
      inC_MkU hΘ (.nil _) rfl rfl
      (fun j h1 h2 => absurd h2 (by simp; omega))
      (fun h => absurd h (by simp))
      (fun k h1 h2 => absurd h2 (by simp; omega))
      (by wsimp) (by wsimp)
      (fun j h1 h2 => absurd h2 (by simp; omega))
      (fun π' h hne => absurd ((pathOf_iff _ _).1 h) hne)
      ⟨fun h => absurd h (by simp), fun _ => ⟨by wsimp, by wsimp⟩⟩
      (fun j h1 h2 => absurd h2 (by simp; omega))
      (fun t ht => absurd ht (by simp))
      (by wsimp)
      (fun j => absurd j.2 (by simp))
      (fun t => absurd t.2 (by simp)))
    ?hdisch ?hroot⟩⟩
  case hdisch => ext ⟨a, r, p⟩; wsimp
  case hroot => wsimp

theorem typable_s : Typable Ps b := by
  obtain ⟨A', N', U', h⟩ := hprog_s
  exact ⟨A', N', U', _, h⟩

/-- `DeclaredAnnotations` is the only condition of `Admitted` that `Ps` fails. -/
theorem only_declared_s :
    ConsistentAnnotations Ps b ∧ SinglyBound Ps.main Ps.funs b.L b.R ∧ Typable Ps b ∧
      ¬ DeclaredAnnotations Ps b ∧ ¬ Admitted Ps b :=
  ⟨hcons_s, hsb_s, typable_s, rejected_s, fun h => rejected_s h.2.1⟩

/-- Without `DeclaredAnnotations`, the conclusion of `thm_type_safety` fails
already at the zero-step run: the initial configuration of `Ps` is not well
formed at `Θ_{Ps;b}`, for any zero cursor and any result type. The failing
clause is adequacy's declaredness at the region `R1` of `f`'s scheme. -/
theorem initial_not_wf_s (c₀ : Cursor) (τ : Ty) :
    ¬ CfgWF Ps.decls Ps.funs (programTheta Ps b) b [] (initM b c₀) Ps.main τ := by
  rintro ⟨-, -, Sg, C, A, N, U, A', N', U', lres, -, -, -, -, hinv, -⟩
  have hdecl := hinv.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨τ₁, h₁, hd⟩ := hdecl rR1 (by
    simp only [AdeqScope.compRegions]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))))
    simp [Scheme.locs, fd, scheme, locRegions, Loc.root])
  rw [hΘ1] at h₁; cases h₁
  exact foo_undeclared hd

/-! ### Program `P` is typable

T-LetRegion has no premise relating its annotation to the result type, so `P`,
whose result `MkU L^R []` has type `U ≠ Foo`, is typable (`typable`). So `P` is
rejected by `DeclaredAnnotations` (item 1) alone (`only_declared`). -/

/-- `B(P;b)` is the bootstrap pair alone: it has no `letregion` family. -/
theorem brel_iff {R : Region} {τ : Ty} :
    BRel P b R τ ↔ R = rR ∧ τ = tU := by
  simp [BRel, P, b]

/-- `Θ_{P;b} = {R ↦ U}`. The undeclared annotation is `R2`'s type only inside
the body (T-LetRegion's `Θ_{P;b}[R2 ↦ Foo]`), and `R2 ∉ dom Θ_{P;b}`. -/
theorem theta_iff {R : Region} {τ : Ty} :
    programTheta P b R = some τ ↔ R = rR ∧ τ = tU :=
  ⟨fun h => brel_iff.1 (brel_of_programTheta h), fun h => programTheta_of hcons (brel_iff.2 h)⟩

/-- `R2 ∉ dom Θ_{P;b}`: T-LetRegion's premise `Θ(R2) = none`. -/
theorem hΘ2_none : programTheta P b rR2 = none := by
  cases h : programTheta P b rR2 with
  | none => rfl
  | some τ => exact absurd (theta_iff.1 h).1 (by decide)

theorem P_decls : P.decls = decls := rfl
theorem P_funs : P.funs = [] := rfl
theorem P_main : P.main = main := rfl

theorem hΘP : programTheta P b rR = some tU := theta_iff.2 ⟨rfl, rfl⟩

/-- Only `R` has a path at `Θ_{P;b}` (`R2` has its path inside the body, at
`Θ_{P;b}[R2 ↦ Foo]`). -/
theorem regPath_P_iff {R : Region} {π : Path} :
    RegPath decls (programTheta P b) R π ↔ R = rR ∧ π = [] := by
  simp only [RegPath, theta_iff, pathOf_iff]
  constructor
  · rintro ⟨τ, ⟨rfl, -⟩, rfl⟩; simp
  · rintro ⟨rfl, rfl⟩; exact ⟨tU, ⟨rfl, rfl⟩, rfl⟩

/-- Only `R` has descendants at `Θ_{P;b}`. -/
theorem inDesc_P_iff {R : Region} {π π' : Path} :
    InDesc decls (programTheta P b) R π π' ↔ R = rR ∧ π = [] ∧ π' = [] := by
  constructor
  · rintro ⟨τR, τp, πc, h1, h2, h3, rfl⟩
    obtain ⟨rfl, rfl⟩ := typeAt_iff.1 h2
    obtain rfl := (pathOf_iff _ _).1 h3
    obtain ⟨rfl, -⟩ := theta_iff.1 h1; simp
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨tU, tU, [], hΘP, .nil _, .nil _, rfl⟩

section typingP

attribute [local simp] regPath_P_iff inDesc_P_iff regPath_update inDesc_update typeAt_iff pathOf_iff
  hΘP P_decls P_funs P_main

local macro "wsimpP" : tactic => `(tactic| simp [ρ0, Loc.root, rootFamily, bootA, constFam,
  famDescUpdate, AEnv.set, AEnv.insertUnstarted, AEnv.remove, Function.update_apply, InFieldLinks,
  LocExpr.IsAdvField, aL, rR, rR2, Loc.mk.injEq, Pos.mk.injEq, RegionFreshEnvs, TEnv.regions,
  LocSet.regions, CEnv.regions, AEnv.regionsOcc, locRegions, LocExpr.locs, LocExpr.bareRegions,
  AObs])

/-- The T-Program derivation of `P`. Its T-LetRegion node has annotation `Foo`
and result `U@L^R`; no premise relates the two, and no premise of
T-Program or of the typing judgment asks an annotation to be declared. The body
is typed at `Θ_{P;b}[R2 ↦ Foo]`. -/
theorem hprog : ∃ A' N' U', Nonempty
    (ProgType (programTheta P b) P b.R b.L A' N' U' ⟨tU, Loc.root aL rR⟩) := by
  refine ⟨_, _, _, ⟨ProgType.tProg _ _ _ _ tU wfDecl (fun i => absurd i.2 (by simp [P]))
    (by simp [P]) ⟨by simp [P], by simp [P, main, Expr.locvals]⟩ hΘP
    (HasType.tRegion _ _ _ _ _ _ _ _ _ rR2 tFoo _ ⟨tU, Loc.root aL rR⟩ hΘ2_none ?hfreshR
      (HasType.tData _ _ _ _ _ _ kMkU aL ρ0 [] tU tU [] (fun _ => aL) (fun _ => aL)
        (constFam decls (programTheta P b) rR aL)
        inC_MkU (by rw [Function.update_of_ne (by decide)]; exact hΘP) (.nil _) rfl rfl
        (fun j h1 h2 => absurd h2 (by simp; omega))
        (fun h => absurd h (by simp))
        (fun k h1 h2 => absurd h2 (by simp; omega))
        (by wsimpP) (by wsimpP)
        (fun j h1 h2 => absurd h2 (by simp; omega))
        (fun π' h hne => absurd ((pathOf_iff _ _).1 h) hne)
        ⟨fun h => absurd h (by simp), fun _ => ⟨by wsimpP, by wsimpP⟩⟩
        (fun j h1 h2 => absurd h2 (by simp; omega))
        (fun t ht => absurd ht (by simp))
        (by wsimpP)
        (fun j => absurd j.2 (by simp))
        (fun t => absurd t.2 (by simp)))
      (by decide) ?hNR ?hUR)
    ?hdisch ?hroot⟩⟩
  case hfreshR => wsimpP; intro x _ h _; simp [h]
  case hNR => wsimpP; intro l h1 h2 _ _ h3; simp [h3] at h2
  case hUR => wsimpP
  case hdisch => ext ⟨a, r, p⟩; wsimpP
  case hroot => wsimpP

end typingP

/-- `P` is typable. -/
theorem typable : Typable P b := by
  obtain ⟨A', N', U', h⟩ := hprog
  exact ⟨A', N', U', _, h⟩

/-- `DeclaredAnnotations` (item 1, the `letregion` annotations) is the only
condition of `Admitted` that `P` fails. -/
theorem only_declared :
    ConsistentAnnotations P b ∧ SinglyBound P.main P.funs b.L b.R ∧ Typable P b ∧
      ¬ DeclaredAnnotations P b ∧ ¬ Admitted P b :=
  ⟨hcons, hsb, typable, rejected, fun h => rejected h.2.1⟩

/-- The catalog's claim for `Ps` (`Claim.UndeclaredOnly`): `DeclaredAnnotations` fails and the other
three conditions of `Admitted` hold. -/
theorem claim_rejection_s : Claim.UndeclaredOnly Ps b := ⟨rejected_s, hcons_s, hsb_s, typable_s⟩

/-- The catalog's claim for `P` (`Claim.UndeclaredOnly`). -/
theorem claim_rejection : Claim.UndeclaredOnly P b := ⟨rejected, hcons, hsb, typable⟩

end SoCal.Examples.Illegal.I29
