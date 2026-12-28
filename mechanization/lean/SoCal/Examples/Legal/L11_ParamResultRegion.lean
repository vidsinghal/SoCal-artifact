/-
L11 (legal source program): a formal parameter region equal to the formal
result region.

Purpose. A boundary probe of lem:sigma-split's claim that calls "at a formal
parameter region equal to the formal result region" are handled. The scheme of
`h` quantifies its parameter `L1^R0` and its result `L0^R0` at ONE formal region
`R0`, so T-App's consistency premise forces the argument location and the
output location to one position. The call passes a value already written at
`L5^R2` (position `R2.ε`, cell 0) and writes its result at `L6^R2`, a later
pending location at the same position obtained with `after`. It exercises
T-FunctionDef with a parameter at the result region (the parameter `L1^R0` in
`Σ` while `A = {R0 ↦ F_L0}`), T-LetLoc-After, T-App with argument and output at
one position, and D-App with a `σ` whose single domain region `R0` has target
position `Rf.ε` and atom map `a_R0 = {L1 ↦ Lf, L0 ↦ Lg}`; and the ten-step
run D-LetRegion, D-LetLoc-Start, D-DataConstructor, D-Let-Val, D-LetLoc-After
(a traversal of `MkU`), D-App, D-Case, D-DataConstructor, D-Let-Val,
D-DataConstructor.

Listing: generated from `mechanization/examples/programs/L11.program.json` on its page (atoms `L` = `aL`, `L0` = `aL0`, `L1` = `aL1`, `L5` = `aL5`, `L6` = `aL6`; regions `R` = `rR`, `R0` = `rR0`, `R2` = `rR2`; variables `h` = `vf`, `x` = `vx`, `a` = `va`, `c` = `vc`).
The program data (`decls`, `scheme`, `fbody`, `fd`, the parts of `main`, `P`, `b` and the
symbols) is generated into `SoCal.Examples.Programs.L11`.

Classification: legal source program. Proved: `Admitted P b`; a ten-step run
to `locval(L^R)`; the final store `[(Rf.ε[0], MkU), (Rf.ε[1], MkU), (R.ε[0],
MkU)]`: the argument at cell 0 of `Rf.ε`, the call's result at cell 1 of the
same position, the main result at `R.ε[0]`; traversals of `U` reading the
call's result at `Rf.ε[1]` (from the cursor `after` computed) and the main
result at `R.ε[0]`; `thm_type_safety` at the initial and final
configurations.
`B(P;b)` has no `letregion` family, so `R2 ∉ dom Θ_{P;b}` (T-LetRegion's
premise); the `letregion` body is typed at `Θ_{P;b}[R2 ↦ U]` (`Θ2`), including
T-App at the call, and T-LetRegion masks `R2` out of the outputs. `h`'s
definition (FunOk) is checked at `Θ_{P;b}`.
-/
import SoCal.Examples.CommonSafety
import SoCal.Examples.ClaimShapes
import SoCal.Examples.Programs.L11

namespace SoCal.Examples.Legal.L11

open SoCal SoCal.Examples

/-- The region D-LetRegion picks fresh in the run. -/
def rRf : Region := ⟨20⟩
/-- The atom D-LetLoc-Start picks fresh in the run. -/
def aLf : Atom := ⟨20⟩
/-- The atom D-LetLoc-After picks fresh in the run. -/
def aLg : Atom := ⟨21⟩
/-- The function, `h` on the page and in the program file. -/
def vf : Var := vh
def ρ0 : Pos := ⟨rR, []⟩

/-- The zero cursor of `U`. -/
def c0 : Cursor := .mk 0 fun _ => none

@[simp] theorem P_decls : P.decls = decls := rfl
@[simp] theorem P_funs : P.funs = [fd] := rfl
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

/-- The regions `B(P; b)` types, all at `U`. `B(P;b)` has no `letregion`
family, so the local region `R2` is not among them. -/
def IsReg (R : Region) : Prop := R = rR ∨ R = rR0

/-- `B(P;b)` relates exactly the regions of `IsReg`, all to `U`; `R2` is not
among them (`B(P;b)` has no `letregion` family). -/
theorem brel_iff {R : Region} {τ : Ty} : BRel P b R τ ↔ IsReg R ∧ τ = tU := by
  simp [BRel, P, fd, scheme, b, IsReg, Loc.root]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨h, rfl⟩ | ⟨rfl, rfl⟩) <;> simp_all
  · rintro ⟨h | h, rfl⟩ <;> subst h <;> simp

theorem hcons : ConsistentAnnotations P b := by
  intro R τ₁ τ₂ h₁ h₂
  rw [(brel_iff.1 h₁).2, (brel_iff.1 h₂).2]

/-- `dom Θ_{P;b}` is `IsReg`, all at `U`; in particular `R2 ∉ dom Θ_{P;b}`
(T-LetRegion reads the body at `Θ_{P;b}[R2 ↦ U]`, `Θ2`). -/
theorem theta_iff {R : Region} {τ : Ty} : programTheta P b R = some τ ↔ IsReg R ∧ τ = tU :=
  ⟨fun h => brel_iff.1 (brel_of_programTheta h), fun h => programTheta_of hcons (brel_iff.2 h)⟩

theorem hΘ : programTheta P b rR = some tU := theta_iff.2 ⟨.inl rfl, rfl⟩
theorem hΘ0 : programTheta P b rR0 = some tU := theta_iff.2 ⟨.inr rfl, rfl⟩

theorem hΘf : programTheta P b rRf = none := by
  unfold programTheta
  split_ifs with h
  · obtain ⟨τ, h⟩ := h
    rcases (brel_iff.1 h).1 with h | h <;> simp [rRf, rR, rR0] at h
  · rfl

/-- `R2 ∉ dom Θ_{P;b}`: T-LetRegion's premise `Θ(R2) = none`. -/
theorem hΘ2_none : programTheta P b rR2 = none := by
  unfold programTheta
  split_ifs with h
  · obtain ⟨τ, h⟩ := h
    rcases (brel_iff.1 h).1 with h | h <;> simp [rR, rR2, rR0] at h
  · rfl

/-- `Θ` inside the `letregion`: `Θ_{P;b}[R2 ↦ U]`, the annotation's type. -/
noncomputable abbrev Θ2 : Theta := Function.update (programTheta P b) rR2 (some tU)

/-- `R2 ↦ U` holds in the body's `Θ2`, not in `Θ_{P;b}`. -/
theorem hΘ2 : Θ2 rR2 = some tU := by simp [Θ2]

theorem hΘ2R : Θ2 rR = some tU := by
  rw [Θ2, Function.update_of_ne (by decide)]; exact hΘ

/-- The regions with a path at `Θ_{P;b}` are those of `IsReg`, each with the
empty path; `R2` has none at `Θ_{P;b}` (it has the empty path at `Θ2`, through
`regPath_update`). -/
theorem regPath_iff {R : Region} {π : Path} :
    RegPath decls (programTheta P b) R π ↔ IsReg R ∧ π = [] := by
  simp [RegPath, theta_iff, pathOf_iff]

theorem hdecl : DeclaredAnnotations P b := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [P, main, mainStart, mainLet, mainAfter, mainLetC, mainApp, fd, fbody, Expr.letregions, Pat.listLetregions,
      Pat.letregions]
    exact ⟨_, List.mem_singleton_self _, rfl⟩
  · simp [P, main, mainStart, mainLet, mainAfter, mainLetC, mainApp, fd, fbody, Expr.starts, LocExpr.starts,
      Pat.listStarts, Pat.starts]
    exact ⟨_, List.mem_singleton_self _, rfl⟩
  · simp [P, fd, scheme]; exact ⟨_, List.mem_singleton_self _, rfl⟩
  · exact ⟨_, List.mem_singleton_self _, rfl⟩

theorem hsb : SinglyBound P.main P.funs b.L b.R := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro ab hab
    simp [P, main, mainStart, mainLet, mainAfter, mainLetC, mainApp, Expr.atomBinders] at hab
    rcases hab with rfl | rfl <;> decide
  · intro rb hrb
    simp [P, main, mainStart, mainLet, mainAfter, mainLetC, mainApp, Expr.regionBinders] at hrb
    subst hrb
    decide
  · intro i hi
    simp at hi; subst hi
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha
      simp [FunDecl.boundAtoms, fd, scheme, fbody, Expr.atomBinders, Pat.listAtomBinders,
        Pat.atomBinders] at ha
      rcases ha with rfl | rfl <;>
        exact ⟨by decide, fun j hj hne => absurd (by simpa using hj) hne⟩
    · intro r hr
      simp [FunDecl.boundRegions, fd, scheme, fbody, Expr.regionBinders, Pat.listRegionBinders,
        Pat.regionBinders] at hr
      subst hr
      exact ⟨by decide, fun j hj hne => absurd (by simpa using hj) hne⟩
    · intro ab hab
      simp [fd, fbody, Expr.atomBinders, Pat.listAtomBinders, Pat.atomBinders] at hab
    · intro rb hrb
      simp [fd, fbody, Expr.regionBinders, Pat.listRegionBinders, Pat.regionBinders] at hrb

theorem hzero : IsZeroCursor P.decls b.τ c0 :=
  .mk _ _ (fun _ => tU) (fun κ => by simpa using not_inFac κ : ∀ κ, _ ↔ InFac decls tU κ)
    (by simp) (by simp)


/-- The regions with descendants at `Θ_{P;b}` are those of `IsReg`, each with
empty paths; `R2` has none at `Θ_{P;b}` (it has them at `Θ2`, through
`inDesc_update`). -/
theorem inDesc_iff {R : Region} {π π' : Path} :
    InDesc decls (programTheta P b) R π π' ↔ IsReg R ∧ π = [] ∧ π' = [] := by
  constructor
  · rintro ⟨τR, τp, πc, h1, h2, h3, rfl⟩
    obtain ⟨hR, rfl⟩ := theta_iff.1 h1
    obtain ⟨rfl, rfl⟩ := typeAt_iff.1 h2
    obtain rfl := (pathOf_iff _).1 h3
    exact ⟨hR, rfl, rfl⟩
  · rintro ⟨hR, rfl, rfl⟩
    exact ⟨tU, tU, [], theta_iff.2 ⟨hR, rfl⟩, .nil _, .nil _, rfl⟩

attribute [local simp] inDesc_iff regPath_iff regPath_update inDesc_update typeAt_iff pathOf_iff
  theta_iff hΘ hΘ0

local macro "wsimp" : tactic => `(tactic| simp [ρ0, Loc.root, rootFamily, bootA, constFam,
  famDescUpdate, AEnv.set, AEnv.start, AEnv.insertUnstarted, AEnv.remove, Function.update_apply,
  InFieldLinks,
  LocExpr.IsAdvField, aL, aL5, aL6, aL1, aL0, rR, rR2, rR0, IsReg, Pos.extend, Loc.mk.injEq, Pos.mk.injEq,
  AObs, AtomFreshEnvs, RegionFreshEnvs, TEnv.atoms, TEnv.regions, LocSet.atoms, LocSet.regions,
  CEnv.atoms, CEnv.regions, AEnv.atoms, AEnv.regionsOcc, locAtoms, locRegions, LocExpr.locs,
  LocExpr.bareRegions, fd, scheme, paramEnv])

/-! ### T-FunctionDef for `f` -/

/-- The output allocation environment of `f`'s body is `{R0 ↦ F_L0}` again. -/
theorem bootA_fdu :
    AEnv.set (bootA decls (programTheta P b) rR0 aL0) rR0
      (.started (famDescUpdate decls (programTheta P b)
        (constFam decls (programTheta P b) rR0 aL0) rR0 [] aL0)) =
    bootA decls (programTheta P b) rR0 aL0 := by
  funext R
  by_cases h : R = rR0
  · subst h
    simp only [AEnv.set, Function.update_self, bootA, ite_true]
    congr 2
    funext π
    simp [famDescUpdate, constFam, InDesc, IsReg]
  · simp [AEnv.set, bootA, h]

/-- Transport a derivation along an equation of its output allocation environment. -/
def castA' {DD : Decls} {FD : List FunDecl} {Θ : Theta} {Γ : TEnv} {Sg : LocSet} {C : CEnv}
    {A A₁ A₂ : AEnv} {N U N' U' : LocSet} {e : Expr} {t : LTy} (h : A₁ = A₂)
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A₁, N', U', e, t⟩) :
    HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A₂, N', U', e, t⟩ := h ▸ D

/-- The clause body `MkU L0^R0 []`, at the clause's environments. -/
noncomputable def clauseData (Γ : TEnv) (Sg : LocSet) : Σ' (N' U' : LocSet),
    HasType P.decls P.funs (programTheta P b)
    ⟨Γ, Sg, fun _ => none,
      bootA P.decls (programTheta P b) rR0 aL0, rootFamily P.decls (programTheta P b) aL0 rR0, ∅,
      AEnv.set (bootA decls (programTheta P b) rR0 aL0) rR0
        (.started (famDescUpdate decls (programTheta P b)
          (constFam decls (programTheta P b) rR0 aL0) rR0 [] aL0)),
      N', U', .datacon kMkU (Loc.root aL0 rR0) [], ⟨tU, Loc.root aL0 rR0⟩⟩ :=
  ⟨_, _, HasType.tData _ _ _ _ _ _ kMkU aL0 ⟨rR0, []⟩ [] tU tU [] (fun _ => aL0) (fun _ => aL0)
    (constFam decls (programTheta P b) rR0 aL0)
    inC_MkU hΘ0 (.nil _) rfl rfl
    (fun j h1 h2 => absurd h2 (by simp; omega))
    (fun h => absurd h (by simp))
    (fun k h1 h2 => absurd h2 (by simp; omega))
    (by wsimp) (by simp [InFieldLinks])
    (fun j h1 h2 => absurd h2 (by simp; omega))
    (fun π' h hne => absurd ((pathOf_iff _).1 h) hne)
    ⟨fun h => absurd h (by simp), fun _ => ⟨by wsimp, by wsimp⟩⟩
    (fun j h1 h2 => absurd h2 (by simp; omega))
    (fun t ht => absurd ht (by simp))
    (by simp [bootA])
    (fun j => absurd j.2 (by simp))
    (fun t => absurd t.2 (by simp))⟩

/-- The body derivation, before `A'` is folded back to `bootA`. -/
noncomputable def bodyDeriv : Σ' (N' U' : LocSet), HasType P.decls P.funs (programTheta P b)
    ⟨paramEnv fd.params fd.scheme.args,
      {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2},
      fun _ => none,
      bootA P.decls (programTheta P b) fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom,
      rootFamily P.decls (programTheta P b) fd.scheme.res.loc.atom fd.scheme.res.loc.pos.region,
      ∅,
      AEnv.set (bootA decls (programTheta P b) rR0 aL0) rR0
        (.started (famDescUpdate decls (programTheta P b)
          (constFam decls (programTheta P b) rR0 aL0) rR0 [] aL0)),
      N', U', fd.body, fd.scheme.res⟩ :=
  ⟨_, _, HasType.tCase _ _ _ _ _ _ _ _ _ (.var vx) tU (Loc.root aL1 rR0) _ _
    (HasType.tVar _ _ _ _ _ _ vx tU tU _ (by simp [fd, scheme, paramEnv])
      (by simp [fd, scheme]) hΘ0 (.nil _))
    (by decide)
    (fun K' τs' h => by
      rw [P_decls, inCtors_iff] at h
      obtain ⟨-, rfl, -⟩ := h
      exact ⟨_, List.mem_singleton_self _, rfl⟩)
    (fun i => match i with
      | ⟨0, _⟩ =>
        PatType.tPat tU (Loc.root aL1 rR0) _ _ _ _ _ _ _ _ _ kMkU [] _ _ [] inC_MkU rfl
          (fun i hi => absurd hi (by simp)) (by simp) List.nodup_nil List.nodup_nil (by simp)
          (clauseData _ _).2.2
      | ⟨n + 1, h⟩ => absurd h (by simp))⟩

noncomputable def funOkF : FunOk P.decls P.funs (programTheta P b) fd :=
  FunOk.tFun fd bodyDeriv.1 bodyDeriv.2.1
    ⟨rfl, rfl, fun i hi _ _ => by
      obtain rfl : i = 0 := by simp [fd] at hi; omega
      rfl, fun _ => rfl⟩
    (by decide) (by simp [fd])
    (castA' bootA_fdu bodyDeriv.2.2)
    (by
      ext ⟨a, r, p⟩
      simp [bodyDeriv, clauseData, fd, scheme, rootFamily, Loc.root, IsReg])
    (by
      ext ⟨a, r, p⟩
      simp [bodyDeriv, clauseData, fd, scheme, Loc.root])
    ⟨_, by first | exact hΘ0 | exact hΘ | exact hΘ1 | exact hΘ3 | exact hΘ3'⟩


/-! ### The T-Program derivation -/

theorem hfun : FunctionLookup P.funs vf scheme [vx] fbody :=
  ⟨fd, List.mem_singleton_self _, rfl, rfl, rfl, rfl, fun _ h _ => List.mem_singleton.1 h⟩

theorem hshape : scheme.Shaped 1 :=
  ⟨rfl, rfl, fun i hi _ _ => by obtain rfl : i = 0 := by omega
                                rfl, fun _ => rfl⟩

theorem hcons_call : ∀ i κ (_hi : i < scheme.quant.length) (_hκ : κ < scheme.quant.length)
    (hi' : i < [Loc.root aL5 rR2, Loc.root aL6 rR2].length)
    (hκ' : κ < [Loc.root aL5 rR2, Loc.root aL6 rR2].length),
    scheme.quant[i].2 = scheme.quant[κ].2 →
      [Loc.root aL5 rR2, Loc.root aL6 rR2][i].pos = [Loc.root aL5 rR2, Loc.root aL6 rR2][κ].pos := by
  intro i κ hi hκ _ _ _
  simp [scheme] at hi hκ
  rcases i with _ | _ | i <;> rcases κ with _ | _ | κ <;> first | rfl | omega

/-- The family at `R2` after `a` is written: `F_L5` again. -/
noncomputable def F5 : Path → Option Atom :=
  famDescUpdate decls Θ2 (constFam decls Θ2 rR2 aL5) rR2 [] aL5

theorem hprog : ∃ A' N' U', Nonempty
    (ProgType (programTheta P b) P b.R b.L A' N' U' ⟨tU, Loc.root aL rR⟩) := by
  refine ⟨_, _, _, ⟨ProgType.tProg _ _ _ _ tU wfDecl
    (fun i => match i with | ⟨0, _⟩ => funOkF | ⟨n + 1, h⟩ => absurd h (by simp)) (by simp [fd])
    ⟨by simp [fd, fbody, Expr.locvals, Val.locvals, Pat.listLocvals, Pat.locvals],
      by simp [main, mainStart, mainLet, mainAfter, mainLetC, mainApp, Expr.locvals,
        Val.locvals]⟩ hΘ
    (HasType.tRegion _ _ _ _ _ _ _ _ _ rR2 tU mainStart ⟨tU, Loc.root aL rR⟩ hΘ2_none ?hfreshR
      (HasType.tStart _ _ _ _ _ _ _ _ _ aL5 rR2 tU mainLet ⟨tU, Loc.root aL rR⟩
        ?hAphi hΘ2 ?hfresh5 ?hN5 (by wsimp)
        (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ va tU (Loc.root aL5 rR2) _ mainAfter _
          (HasType.tData _ _ _ _ _ _ kMkU aL5 ⟨rR2, []⟩ [] tU tU [] (fun _ => aL5) (fun _ => aL5)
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
            (by wsimp; rfl)
            (fun j => absurd j.2 (by simp))
            (fun t => absurd t.2 (by simp)))
          (HasType.tAfter _ _ _ _ _ _ _ _ _ aL6 aL5 ⟨rR2, []⟩ tU tU F5 mainLetC
            ⟨tU, Loc.root aL rR⟩
            (by wsimp) (by simp [Loc.root]) hΘ2 (.nil _) (by wsimp) (by wsimp)
            (fun h => absurd rfl h)
            (fun πc h hne => absurd ((pathOf_iff _).1 h) hne)
            ?hfresh6 ?hN6 (by wsimp) (by (try unfold F5); wsimp; rfl)
            (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vc tU (Loc.root aL6 rR2) _ _ _
              (HasType.tApp _ _ _ _ _ _ vf scheme [vx] fbody [Loc.root aL5 rR2, Loc.root aL6 rR2]
                [.var va] (Loc.root aL6 rR2) tU hfun hshape rfl hcons_call rfl hΘ2 (.nil _)
                (by wsimp) (by wsimp) (by (try unfold F5); wsimp)
                (fun πc h hne => absurd ((pathOf_iff _).1 h) hne)
                (fun πc h hne => absurd ((pathOf_iff _).1 h) hne)
                (fun πc h hne => absurd ((pathOf_iff _).1 h) hne)
                (fun i => match i with
                  | ⟨0, _⟩ => HasType.tVar _ _ _ _ _ _ va tU tU (Loc.root aL5 rR2) (by simp)
                      (by simp) hΘ2 (.nil _)
                  | ⟨n + 1, h⟩ => absurd h (by simp)))
              (HasType.tData _ _ _ _ _ _ kMkU aL ⟨rR, []⟩ [] tU tU [] (fun _ => aL) (fun _ => aL)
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
                (by wsimp)
                (fun j => absurd j.2 (by simp))
                (fun t => absurd t.2 (by simp)))))))
      (by simp [Loc.root, rR, rR2]) ?hNR ?hUR)
    ?hdisch ?hroot⟩⟩
  case hfreshR => wsimp; intro x _ h _; rw [h]; decide
  case hAphi => wsimp
  case hfresh5 =>
    wsimp
    refine ⟨?_, fun x h _ _ => by rw [h]; decide⟩
    intro R F hA π hF
    split_ifs at hA with h1 h2 <;> cases hA
    unfold constFam at hF
    split_ifs at hF
    simp at hF
  case hN5 => wsimp
  case hfresh6 =>
    wsimp
    refine ⟨?_, ?_, ?_⟩
    · intro l le h
      split_ifs at h with h1 h2 <;> cases h <;> subst_vars <;> simp
    · intro R F hA π hF
      split_ifs at hA <;> cases hA <;> simp only [famDescUpdate, constFam] at hF <;>
        split_ifs at hF <;> simp at hF
    · rintro l (⟨h, -⟩ | ⟨h, -⟩) - <;> rw [h] <;> decide
  case hN6 => wsimp
  case hNR =>
    wsimp
    rintro ⟨a, ⟨r, p⟩⟩ (⟨⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩, h4⟩ | ⟨h1, h2, h3⟩) hne1 hne2 <;> simp_all
  case hUR => wsimp
  case hdisch => ext ⟨a, r, p⟩; wsimp; intro h1 h2 h3; simp [h1, h2, h3]
  case hroot => wsimp

theorem typable : Typable P b := by
  obtain ⟨A', N', U', h⟩ := hprog
  exact ⟨A', N', U', _, h⟩

theorem admitted : Admitted P b := ⟨hcons, hdecl, hsb, typable⟩


/-! ### The run: ten steps -/

theorem ms_cons {DD : Decls} {FD : List FunDecl} {Θ Θ₁ Θ₂ : Theta} {S S₁ S₂ : Store}
    {M M₁ M₂ : MEnv} {e e₁ e₁' e₂ : Expr} (h : Nonempty (Step DD FD Θ S M e Θ₁ S₁ M₁ e₁))
    (he : e₁ = e₁') (r : MultiStep DD FD Θ₁ S₁ M₁ e₁' Θ₂ S₂ M₂ e₂) :
    MultiStep DD FD Θ S M e Θ₂ S₂ M₂ e₂ := by
  subst he; obtain ⟨h⟩ := h; exact .step _ _ _ _ _ _ _ _ _ _ _ _ h r

/-- `ms_cons` with the location map rewritten too. -/
theorem ms_cons' {DD : Decls} {FD : List FunDecl} {Θ Θ₁ Θ₂ : Theta} {S S₁ S₂ : Store}
    {M M₁ M₁' M₂ : MEnv} {e e₁ e₁' e₂ : Expr} (h : Nonempty (Step DD FD Θ S M e Θ₁ S₁ M₁ e₁))
    (hM : M₁ = M₁') (he : e₁ = e₁') (r : MultiStep DD FD Θ₁ S₁ M₁' e₁' Θ₂ S₂ M₂ e₂) :
    MultiStep DD FD Θ S M e Θ₂ S₂ M₂ e₂ := by
  subst he hM; obtain ⟨h⟩ := h; exact .step _ _ _ _ _ _ _ _ _ _ _ _ h r

/-- `ms_cons`, counting the step. -/
theorem ns_cons {DD : Decls} {FD : List FunDecl} {k : ℕ} {Θ Θ₁ Θ₂ : Theta} {S S₁ S₂ : Store}
    {M M₁ M₂ : MEnv} {e e₁ e₁' e₂ : Expr} (h : Nonempty (Step DD FD Θ S M e Θ₁ S₁ M₁ e₁))
    (he : e₁ = e₁') (r : SoCal.Exec.NSteps DD FD k Θ₁ S₁ M₁ e₁' Θ₂ S₂ M₂ e₂) :
    SoCal.Exec.NSteps DD FD (k + 1) Θ S M e Θ₂ S₂ M₂ e₂ := by
  subst he; exact .succ h r

/-- `ms_cons'`, counting the step. -/
theorem ns_cons' {DD : Decls} {FD : List FunDecl} {k : ℕ} {Θ Θ₁ Θ₂ : Theta} {S S₁ S₂ : Store}
    {M M₁ M₁' M₂ : MEnv} {e e₁ e₁' e₂ : Expr} (h : Nonempty (Step DD FD Θ S M e Θ₁ S₁ M₁ e₁))
    (hM : M₁ = M₁') (he : e₁ = e₁') (r : SoCal.Exec.NSteps DD FD k Θ₁ S₁ M₁' e₁' Θ₂ S₂ M₂ e₂) :
    SoCal.Exec.NSteps DD FD (k + 1) Θ S M e Θ₂ S₂ M₂ e₂ := by
  subst he hM; exact .succ h r

/-- `Θ_{P;b}` after D-LetRegion: `Rf ↦ U` added. -/
noncomputable def Θ1 : Theta := Function.update (programTheta P b) rRf (some tU)

theorem hΘ1f : Θ1 rRf = some tU := by simp [Θ1]
theorem hΘ1R : Θ1 rR = some tU := by simp [Θ1, rR, rRf, IsReg]

/-- The cursor one past the `MkU` at cell 0. -/
def c1 : Cursor := .mk 1 fun _ => none

/-- The initial location map `{L^R ↦ c₀}`. -/
def M0 : MEnv := initM b c0
/-- After D-LetLoc-Start with fresh atom `Lf`: `Lf^Rf ↦ c₀` added. -/
def M1 : MEnv := Function.update M0 (Loc.root aLf rRf) (some c0)
/-- After D-LetLoc-After with fresh atom `Lg`: `Lg^Rf ↦ ⟨1⟩` added. -/
def M2 : MEnv := Function.update M1 (Loc.root aLg rRf) (some c1)

def S1 : Store := [(⟨⟨rRf, []⟩, 0⟩, kMkU)]
def S2 : Store := S1 ++ [(⟨⟨rRf, []⟩, 1⟩, kMkU)]
def SFin : Store := S2 ++ [(⟨ρ0, 0⟩, kMkU)]
def eFin : Expr := .val (.locval (Loc.root aL rR))

theorem notin_M0_atoms {a : Atom} (ha : a ≠ aL) : a ∉ M0.atoms := by
  rintro ⟨l, hl, he⟩
  by_cases h : l = Loc.root aL rR
  · subst h; exact ha he.symm
  · simp [M0, initM, Function.update_of_ne h] at hl

theorem notin_M1_atoms {a : Atom} (ha : a ≠ aL) (ha' : a ≠ aLf) : a ∉ M1.atoms := by
  rintro ⟨l, hl, he⟩
  by_cases h : l = Loc.root aLf rRf
  · subst h; exact ha' he.symm
  · simp only [M1, Function.update_of_ne h] at hl; exact notin_M0_atoms ha ⟨l, hl, he⟩

theorem notin_M0_regions {R : Region} (hR : R ≠ rR) : R ∉ M0.regions := by
  rintro ⟨l, hl, he⟩
  by_cases h : l = Loc.root aL rR
  · subst h; exact hR he.symm
  · simp [M0, initM, Function.update_of_ne h] at hl

theorem mres_M1_Lf : MRes decls Θ1 M1 (Loc.root aLf rRf) c0 :=
  ⟨[], [], tU, tU, c0, by simp [M1, Loc.root], rfl, hΘ1f, .nil _, .nil _, rfl⟩

theorem mres_M2_Lf : MRes decls Θ1 M2 (Loc.root aLf rRf) c0 :=
  ⟨[], [], tU, tU, c0, by simp [M2, M1, Loc.root, aLf, aLg], rfl, hΘ1f, .nil _, .nil _, rfl⟩

theorem mres_M2_Lg : MRes decls Θ1 M2 (Loc.root aLg rRf) c1 :=
  ⟨[], [], tU, tU, c1, by simp [M2, Loc.root], rfl, hΘ1f, .nil _, .nil _, rfl⟩

theorem mres_M2_L : MRes decls Θ1 M2 (Loc.root aL rR) c0 :=
  ⟨[], [], tU, tU, c0, by simp [M2, M1, M0, initM, Loc.root, aL, aLf, aLg], rfl, hΘ1R, .nil _,
    .nil _, rfl⟩

theorem isCursor0 : IsCursor decls tU c0 :=
  .mk _ _ _ (fun _ => tU) (fun κ => by simpa using not_inFac κ) (by simp) (by simp)

/-- The traversal of a `U` from cursor `c` at `ρ`, where cell `c.idx` holds `MkU`. -/
def vwfU (S : Store) (ρ : Pos) (i : ℕ) (hread : Holds S ρ i kMkU) :
    VWF decls S ρ (.mk i fun _ => none) tU (.mk (i + 1) fun _ => none) :=
  VWF.data ρ i (fun _ => none) tU kMkU [] 0 0 (fun _ => .mk i fun _ => none)
    (fun j => j.elim0) (fun j => j.elim0) (fun _ => .mk (i + 1) fun _ => none)
    (.mk _ _ _ (fun _ => tU) (fun κ => by simpa using not_inFac κ) (by simp) (by simp)) hread
    inC_MkU rfl rfl rfl (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) rfl
    (fun k => k.elim0)

/-- The clause vector after D-App's substitutions: the output is `Lg^Rf`. -/
def patsRun : List Pat := [.mk kMkU [] (.datacon kMkU (Loc.root aLg rRf) [])]

theorem hcons_run : ∀ i κ (_hi : i < scheme.quant.length) (_hκ : κ < scheme.quant.length)
    (hi' : i < [Loc.root aLf rRf, Loc.root aLg rRf].length)
    (hκ' : κ < [Loc.root aLf rRf, Loc.root aLg rRf].length),
    scheme.quant[i].2 = scheme.quant[κ].2 →
      [Loc.root aLf rRf, Loc.root aLg rRf][i].pos = [Loc.root aLf rRf, Loc.root aLg rRf][κ].pos := by
  intro i κ hi hκ _ _ _
  simp [scheme] at hi hκ
  rcases i with _ | _ | i <;> rcases κ with _ | _ | κ <;> first | rfl | omega

theorem huniq_run : ∀ κ' bs' e', patsRun[κ']? = some (.mk kMkU bs' e') → κ' = 0 := by
  intro κ' bs' e' h
  rcases κ' with _ | κ'
  · rfl
  · simp [patsRun] at h

/-- The continuation under `let c`, after `L6` is renamed to `Lg`. -/
def tailC : Expr := .datacon kMkU (Loc.root aL rR) []

/-- D-App's `σ` at the call: the one domain region `R0` has target position
`Rf.ε`, and the atom map `a_R0` sends the parameter atom `L1` to `Lf` and the
result atom `L0` to `Lg`. -/
theorem sigma_one_region :
    LocSubst.loc ⟨scheme.quant, [Loc.root aLf rRf, Loc.root aLg rRf]⟩ (Loc.root aL1 rR0) =
        Loc.root aLf rRf ∧
      LocSubst.loc ⟨scheme.quant, [Loc.root aLf rRf, Loc.root aLg rRf]⟩ (Loc.root aL0 rR0) =
        Loc.root aLg rRf := by
  simp [LocSubst.loc, LocSubst.targetPos, LocSubst.pairs, LocSubst.atomMap, scheme, Loc.root,
    Pos.extend, rR0, aL1, aL0]

/-- The run, in exactly 10 steps. -/
theorem run_steps : SoCal.Exec.NSteps P.decls P.funs 10 (programTheta P b) [] (initM b c0) P.main
    Θ1 SFin M2 eFin := by
  -- 1. D-LetRegion, fresh region `Rf`
  refine ns_cons ⟨Step.ctx .hole _ _ _ main _ _ _ _
    (BStep.letRegion (programTheta P b) [] M0 rR2 tU mainStart rRf
      ⟨by simp [Store.regions], notin_M0_regions (by decide), by decide, by decide, hΘf⟩ (by open_region))⟩
    (e₁' := .letloc (Loc.root aL5 rRf) (.start rRf tU)
      (.letE va ⟨tU, Loc.root aL5 rRf⟩ (.datacon kMkU (Loc.root aL5 rRf) [])
        (.letloc (Loc.root aL6 rRf) (.after ⟨tU, Loc.root aL5 rRf⟩)
          (.letE vc ⟨tU, Loc.root aL6 rRf⟩ (.app vf [Loc.root aL5 rRf, Loc.root aL6 rRf] [.var va])
            tailC))))
    (by simp [Ctx.fill, RegRen.expr, mainStart, mainLet, mainAfter, mainLetC, mainApp, tailC,
      Expr.mapLocs, RegRen.loc, RegRen.pos, Region.rename, LocExpr.mapLocs, LTy.mapLoc,
      Val.mapLocs, Loc.root, rR, rR2, rRf, vf]) ?_
  -- 2. D-LetLoc-Start, fresh atom `Lf`
  refine ns_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _
    (BStep.letLocStart Θ1 [] M0 aL5 rRf tU _ aLf c0 hΘ1f hzero
      ⟨notin_M0_atoms (by decide), by decide, by decide⟩ (by open_atom))⟩
    (e₁' := .letE va ⟨tU, Loc.root aLf rRf⟩ (.datacon kMkU (Loc.root aLf rRf) [])
        (.letloc (Loc.root aL6 rRf) (.after ⟨tU, Loc.root aLf rRf⟩)
          (.letE vc ⟨tU, Loc.root aL6 rRf⟩ (.app vf [Loc.root aLf rRf, Loc.root aL6 rRf] [.var va])
            tailC)))
    (by simp [Ctx.fill, AtomRen.expr, Expr.mapLocs, AtomRen.loc, Loc.mapAtom, Atom.rename,
      Loc.root, LTy.mapLoc, Val.mapLocs, LocExpr.mapLocs, tailC, aL, aL5, aL6, aLf]) ?_
  -- 3. D-DataConstructor `MkU` at `Lf^Rf` (cell 0), under `let a`
  refine ns_cons ⟨Step.ctx (.letC va ⟨tU, Loc.root aLf rRf⟩ .hole _) _ _ _
    (.datacon kMkU (Loc.root aLf rRf) []) _ _ _ _
    (BStep.dataCon Θ1 [] M1 kMkU (Loc.root aLf rRf) [] 0 (fun _ => none) mres_M1_Lf)⟩
    rfl ?_
  -- 4. D-Let-Val for `a`
  refine ns_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))⟩
    (e₁' := .letloc (Loc.root aL6 rRf) (.after ⟨tU, Loc.root aLf rRf⟩)
      (.letE vc ⟨tU, Loc.root aL6 rRf⟩
        (.app vf [Loc.root aLf rRf, Loc.root aL6 rRf] [.locval (Loc.root aLf rRf)]) tailC))
    (by simp [Ctx.fill, Expr.subst1, Expr.substV, Val.substV, vecSubst, dropVars, rangeVars,
      renameBinders, Expr.freeVars, tailC, va, vc]) ?_
  -- 5. D-LetLoc-After, the traversal of the `MkU` at cell 0; fresh atom `Lg ↦ ⟨1⟩`
  refine ns_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _
    (BStep.letLocAfter (hwo := by decide) Θ1 S1 M1 aL6 aLf ⟨rRf, []⟩ tU _ aLg c0 c1 mres_M1_Lf
      (vwfU S1 ⟨rRf, []⟩ 0 ⟨0, rfl⟩)
      ⟨notin_M1_atoms (by decide) (by decide), by decide, by decide⟩ (by open_atom))⟩
    (e₁' := .letE vc ⟨tU, Loc.root aLg rRf⟩
        (.app vf [Loc.root aLf rRf, Loc.root aLg rRf] [.locval (Loc.root aLf rRf)]) tailC)
    (by simp [Ctx.fill, AtomRen.expr, Expr.mapLocs, AtomRen.loc, Loc.mapAtom, Atom.rename,
      Loc.root, LTy.mapLoc, Val.mapLocs, tailC, aL, aL6, aLf, aLg]) ?_
  -- 6. D-App under `let c`: Freshen (nothing to rename),
  --    `σ = [L1^R0 ↦ Lf^Rf, L0^R0 ↦ Lg^Rf]` (one domain region, target `Rf.ε`), `x ↦ Lf^Rf`
  refine ns_cons ⟨Step.ctx (.letC vc ⟨tU, Loc.root aLg rRf⟩ .hole tailC) _ _ _ _ _ _ _ _
    (BStep.app Θ1 S1 M2 vf [Loc.root aLf rRf, Loc.root aLg rRf] [.locval (Loc.root aLf rRf)]
      scheme [vx] fbody fbody ⟨[], [], []⟩ ⟨[], [], []⟩ hfun hshape rfl rfl hcons_run
      ⟨List.nodup_nil, List.nodup_nil, List.nodup_nil, by simp, by simp, by simp⟩ rfl (by decide) (by decide) (by decide))⟩
    (e₁' := .letE vc ⟨tU, Loc.root aLg rRf⟩ (.case (.locval (Loc.root aLf rRf)) patsRun) tailC)
    (by simp [Ctx.fill, LocSubst.expr, fbody, patsRun, Expr.mapLocs, Pat.listMapLocs,
      Pat.mapLocs, LocSubst.loc, LocSubst.targetPos, LocSubst.pairs, LocSubst.atomMap,
      Pos.extend, scheme, Expr.substVec, Expr.substV, Val.substV, vecSubst, Pat.listSubstV,
      Pat.substV, Val.mapLocs, dropVars, rangeVars, renameBinders, Expr.freeVars,
      Loc.root, rR0, rRf, aL1, aL0]) ?_
  -- 7. D-Case under `let c`, clause `MkU` (no binders), reading cell 0 of `Rf.ε`
  refine ns_cons' ⟨Step.ctx (.letC vc ⟨tU, Loc.root aLg rRf⟩ .hole tailC) _ _ _
    (.case (.locval (Loc.root aLf rRf)) patsRun) _ _ _ _
    (BStep.case (hwo := by decide) (hpos := by case_pos) Θ1 S1 M2 (Loc.root aLf rRf) patsRun 0 (fun _ => none) kMkU tU [] 0
      [] (.datacon kMkU (Loc.root aLg rRf) []) 0 0
      (fun _ => c0) (fun j => j.elim0) (fun j => j.elim0) (fun _ => c1) []
      mres_M2_Lf ⟨0, rfl⟩ inC_MkU rfl huniq_run rfl (fun h hh _ => absurd hh (by simp))
      rfl rfl rfl (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) rfl
      (fun k => k.elim0) rfl List.nodup_nil (fun a ha => absurd ha (by simp)) (by decide) (by decide) (by decide) (by decide) (by open_case))⟩
    (M₁' := M2) (by simp; rfl)
    (e₁' := .letE vc ⟨tU, Loc.root aLg rRf⟩ (.datacon kMkU (Loc.root aLg rRf) []) tailC)
    (by simp [Ctx.fill, Expr.substVec, Expr.substV, Expr.mapLocs, Loc.mapAtom,
      Atom.renameVec]) ?_
  -- 8. D-DataConstructor `MkU` at `Lg^Rf` (cell 1), under `let c`
  refine ns_cons ⟨Step.ctx (.letC vc ⟨tU, Loc.root aLg rRf⟩ .hole tailC) _ _ _
    (.datacon kMkU (Loc.root aLg rRf) []) _ _ _ _
    (BStep.dataCon Θ1 S1 M2 kMkU (Loc.root aLg rRf) [] 1 (fun _ => none) mres_M2_Lg)⟩
    rfl ?_
  -- 9. D-Let-Val for `c`
  refine ns_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))⟩
    (e₁' := tailC)
    (by simp [Ctx.fill, tailC, Expr.subst1, Expr.substV]) ?_
  -- 10. D-DataConstructor `MkU` at `L^R`
  exact ns_cons ⟨Step.ctx .hole _ _ _ tailC _ _ _ _
    (BStep.dataCon Θ1 S2 M2 kMkU (Loc.root aL rR) [] 0 (fun _ => none) mres_M2_L)⟩
    rfl (.zero _ _ _ _)

theorem run : MultiStep P.decls P.funs (programTheta P b) [] (initM b c0) P.main
    Θ1 SFin M2 eFin :=
  run_steps.multi

/-- The final store: the argument `MkU` at `Rf.ε[0]`, the call's result `MkU`
at `Rf.ε[1]` (the same position, the next cell), the main result at `R.ε[0]`. -/
theorem final_store : SFin =
    [(⟨⟨rRf, []⟩, 0⟩, kMkU), (⟨⟨rRf, []⟩, 1⟩, kMkU), (⟨⟨rR, []⟩, 0⟩, kMkU)] := rfl

/-- The traversal of the main result: `U` from the zero cursor at `R.ε`. -/
def vwfResult : VWF decls SFin ρ0 c0 tU c1 := vwfU SFin ρ0 0 ⟨2, rfl⟩

/-- The traversal of the call's result: `U` from `⟨1⟩` (the cursor
D-LetLoc-After gave `Lg`) at `Rf.ε`. -/
def vwfCall : VWF decls SFin ⟨rRf, []⟩ c1 tU (.mk 2 fun _ => none) :=
  vwfU SFin ⟨rRf, []⟩ 1 ⟨1, rfl⟩

theorem result_reads : Nonempty (VWF decls SFin ρ0 c0 tU c1) ∧
    Nonempty (VWF decls SFin ⟨rRf, []⟩ c1 tU (.mk 2 fun _ => none)) := ⟨⟨vwfResult⟩, ⟨vwfCall⟩⟩

/-- The traversals read exactly `R.ε[0]` and `Rf.ε[1]`, each holding `MkU`;
the argument's cell `Rf.ε[0]` holds `MkU` too. -/
theorem result_tags : vwfResult.reads = {⟨ρ0, 0⟩} ∧ vwfCall.reads = {⟨⟨rRf, []⟩, 1⟩} ∧
    Holds SFin ρ0 0 kMkU ∧ Holds SFin ⟨rRf, []⟩ 1 kMkU ∧ Holds SFin ⟨rRf, []⟩ 0 kMkU := by
  refine ⟨?_, ?_, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩⟩ <;> simp [vwfResult, vwfCall, vwfU, VWF.reads]

/-! ### Type safety, instantiated -/

theorem safe_initial : CfgWF P.decls P.funs (programTheta P b) b [] (initM b c0) P.main tU := by
  obtain ⟨A', N', U', ⟨Dp⟩⟩ := hprog
  exact (thm_type_safety hcons hdecl hsb Dp hzero (.refl _ _ _ _)).2.1

theorem safe_final : Theta.Ext (programTheta P b) Θ1 ∧
    CfgWF P.decls P.funs Θ1 b SFin M2 eFin tU ∧ eFin.IsVal := by
  obtain ⟨A', N', U', ⟨Dp⟩⟩ := hprog
  have h := thm_type_safety hcons hdecl hsb Dp hzero run
  exact ⟨h.1, h.2.1, trivial⟩

/-! ### The catalog's claims

Each theorem below states one claim of `mechanization/examples/programs/L11.claims.json` in the
shape `SoCal.Examples.Claim` gives its kind; `SoCal.Examples.Programs.Claims` (generated) checks it
against the claims file. Admission is `admitted` itself. -/

section claims

open SoCal.Exec

/-- Claim `L11.execution`: the run `run_steps` reaches `locval(L^R)` in exactly 10 steps; its final
store `SFin` (`final_store`) has 3 events in all, writes no address twice, has these events at `R`
(the bootstrap region; the others are at the fresh region `Rf` the run chose), and reads `MkU`
from `R.ε` (`vwfResult`): one final configuration. -/
theorem claim_execution : Claim.ExecStepsStore P b 10 3
    [(⟨⟨rR, []⟩, 0⟩, kMkU)]
    (.node kMkU []) :=
  ⟨c0, hzero, _, _, _, run_steps, rfl, rfl, by decide, _, vwfResult, rfl⟩

/-- Claim `L11.type-safety`: `thm_type_safety` from the initial configuration (`safe_initial`
and `safe_final` are its instances at the first and last configurations of `run`). -/
theorem claim_type_safety : Claim.TypeSafety P b := Claim.TypeSafety.of_admitted admitted hzero

end claims

end SoCal.Examples.Legal.L11
