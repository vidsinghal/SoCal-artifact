/-
L16 (legal source program): two calls of one function whose body binds names.

Purpose. A function `sz` with no parameters whose body binds a location
(`letloc L1^R0 = advanceTags L0^R0 for S`) and a variable (`let x`), and
builds `S Z` at its output. The main expression calls it twice: once into a
region it introduces, once into the bootstrap location. Each D-App freshens
the body (def:freshen) with its own supply: the body's `L1` and `x` become
`A1`, `X1` at the first call and `A2`, `X2` at the second, and D-LetLoc-Advance-
Tags renames the freshened atom again (`B1`, `B2`). It exercises T-FunctionDef
for a body whose allocation family is moved (to `L1`) and restored (to `L0`) by
the final constructor write, T-App twice, and Freshen at two calls; and the
thirteen-step run D-LetRegion, D-LetLoc-Start, then for each call D-App,
D-LetLoc-Advance-Tags, D-DataConstructor, D-Let-Val, D-DataConstructor, with a
D-Let-Val between the calls.

`B(P;b)` has no `letregion` family, so `Θ_{P;b} = {R, R0 ↦ Nat}` and
`R2 ∉ dom Θ_{P;b}` (T-LetRegion's premise); T-LetRegion types the main body,
both T-App nodes included, at `Θ_{P;b}[R2 ↦ Nat]` (`Θ2`), while `sz`'s
T-FunctionDef is checked at `Θ_{P;b}`, and masks `R2` out of its outputs.

The binders a body can freshen are its `letregion` regions (L21–L23), its
`letloc` atoms, clause binders and variables; this example uses a `letloc` atom
and a `let` variable.

Listing: generated from `mechanization/examples/programs/L16.program.json` on its page (atoms `L` = `aL`, `L0` = `aL0`, `L1` = `aL1`, `L5` = `aL5`; regions `R` = `rR`, `R0` = `rR0`, `R2` = `rR2`; variables `sz` = `vf`, `x` = `vx`, `a` = `va`).
The program data (`decls`, `scheme`, `fbody`, `fd`, the parts of `main`, `P`, `b` and the
symbols) is generated into `SoCal.Examples.Programs.L16`.

Classification: legal source program. Proved: `Admitted P b`; a thirteen-step
run to `locval(L^R)`, the two D-App steps using the supplies
`⟨[A1], [], [X1]⟩` and `⟨[A2], [], [X2]⟩`; the final store
`[(Rf.ε[1], Z), (Rf.ε[0], S), (R.ε[1], Z), (R.ε[0], S)]`; traversals of `Nat`
reading `S(Z)` back at both `Rf.ε` and `R.ε`; that at the second call a supply
naming `B1` (the atom the first call's body left live in `M`) is not fit for
Freshen (`second_call_rejects_live_atom`); `thm_type_safety` at the initial
and final configurations.
-/
import SoCal.Examples.CommonSafety
import SoCal.Examples.ClaimShapes
import SoCal.Examples.Programs.L16

namespace SoCal.Examples.Legal.L16

open SoCal SoCal.Examples

/-- The region D-LetRegion picks fresh in the run. -/
def rRf : Region := ⟨20⟩
/-- The atom D-LetLoc-Start picks fresh in the run. -/
def aLf : Atom := ⟨20⟩
/-- The atoms the two D-App steps' supplies give the body's `L1`. -/
def aA1 : Atom := ⟨21⟩
def aA2 : Atom := ⟨23⟩
/-- The atoms the two D-LetLoc-Advance-Tags steps pick fresh. -/
def aB1 : Atom := ⟨22⟩
def aB2 : Atom := ⟨24⟩
/-- The function, `sz` on the page and in the program file. -/
def vf : Var := vsz
/-- The variables the two D-App steps' supplies give the body's `x`. -/
def vX1 : Var := ⟨21⟩
def vX2 : Var := ⟨23⟩
def ρ0 : Pos := ⟨rR, []⟩

/-- The zero cursor of `Nat`. -/
def c0 : Cursor := .mk 0 fun _ => none

@[simp] theorem P_decls : P.decls = decls := rfl
@[simp] theorem P_funs : P.funs = [fd] := rfl
@[simp] theorem P_main : P.main = main := rfl
@[simp] theorem b_R : b.R = rR := rfl
@[simp] theorem b_L : b.L = aL := rfl
@[simp] theorem b_τ : b.τ = tNat := rfl

/-! ### Datatype facts -/

theorem inCtors_iff (τ : Ty) (K : Con) (τs : List Ty) :
    InCtors decls τ K τs ↔ τ = tNat ∧ ((K = kZ ∧ τs = []) ∨ (K = kS ∧ τs = [tNat])) := by
  simp [InCtors, decls, eq_comm, and_comm]

theorem not_inFac (κ : Key) : ¬ InFac decls tNat κ := by
  rintro ⟨τs, τj, hK, -, hj, hne⟩
  rw [inCtors_iff] at hK
  rcases hK with ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
  · simp at hj
  · exact hne (List.mem_singleton.1 (List.mem_of_getElem? hj))

theorem pathOf_iff (π : Path) : PathOf decls tNat π ↔ π = [] := by
  constructor
  · rintro (_ | ⟨_, _, _, _, h, _, _⟩)
    · rfl
    · exact absurd h (not_inFac _)
  · rintro rfl; exact .nil _

theorem typeAt_iff {π : Path} {τ : Ty} : TypeAt decls tNat π τ ↔ π = [] ∧ τ = tNat := by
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
    simp at hK
    rcases hK with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · simp at hτ'
    · simp at hτ'; subst hτ'; exact ⟨_, List.mem_singleton_self _, rfl⟩
  ordered := by
    intro d hd K τs hK
    simp [decls] at hd; subst hd
    simp at hK
    refine ⟨0, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
    rcases hK with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · intro j _ h; simp at h
    · intro j _ h; simp at h; subst h; rfl
  acyclic := by
    intro τ h
    have : ∀ a c, Packs decls a c → False := by
      rintro a c ⟨K, τs, hK, hc, hne⟩
      rw [inCtors_iff] at hK
      rcases hK with ⟨rfl, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
      · simp at hc
      · exact hne (List.mem_singleton.1 hc)
    cases h with
    | single h => exact this _ _ h
    | tail _ h => exact this _ _ h
  inhabited := by
    intro d hd; simp [decls] at hd; subst hd; simp

theorem inC_S : InCtors decls tNat kS [tNat] := (inCtors_iff _ _ _).2 ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
theorem inC_Z : InCtors decls tNat kZ [] := (inCtors_iff _ _ _).2 ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩

@[simp] theorem nf_S : numFactored [tNat] tNat = 0 := by decide
@[simp] theorem nf_Z : numFactored [] tNat = 0 := rfl

/-! ### The source hypotheses -/

/-- The regions `B(P; b)` types, all at `Nat`. `B(P;b)` has no `letregion`
family, so `R2` is not among them (it is typed in the `letregion` body's `Θ2`,
`IsReg2`). -/
def IsReg (R : Region) : Prop := R = rR ∨ R = rR0

/-- The regions of `dom Θ2` (the `letregion` body's `Θ`), all at `Nat`. -/
def IsReg2 (R : Region) : Prop := R = rR ∨ R = rR2 ∨ R = rR0

/-- `B(P;b)` relates exactly the regions of `IsReg`, all to `Nat`; `R2` is not
a family of `B(P;b)`. -/
theorem brel_iff {R : Region} {τ : Ty} : BRel P b R τ ↔ IsReg R ∧ τ = tNat := by
  simp [BRel, P, fd, scheme, b, IsReg, Loc.root]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  · rintro ⟨h | h, rfl⟩ <;> subst h <;> simp

theorem hcons : ConsistentAnnotations P b := by
  intro R τ₁ τ₂ h₁ h₂
  rw [(brel_iff.1 h₁).2, (brel_iff.1 h₂).2]

/-- `dom Θ_{P;b}` is `IsReg`, all at `Nat`; in particular `R2 ∉ dom Θ_{P;b}`
(T-LetRegion reads the body at `Θ_{P;b}[R2 ↦ Nat]`, `Θ2`). -/
theorem theta_iff {R : Region} {τ : Ty} : programTheta P b R = some τ ↔ IsReg R ∧ τ = tNat :=
  ⟨fun h => brel_iff.1 (brel_of_programTheta h), fun h => programTheta_of hcons (brel_iff.2 h)⟩

theorem hΘ : programTheta P b rR = some tNat := theta_iff.2 ⟨.inl rfl, rfl⟩
theorem hΘ0 : programTheta P b rR0 = some tNat := theta_iff.2 ⟨.inr rfl, rfl⟩

/-- `R2 ∉ dom Θ_{P;b}`: T-LetRegion's premise `Θ(R2) = none`. -/
theorem hΘ2_none : programTheta P b rR2 = none := by
  cases h : programTheta P b rR2 with
  | none => rfl
  | some τ => rcases (theta_iff.1 h).1 with h | h <;> simp [rR, rR2, rR0] at h

/-- `Θ` inside the `letregion`: `Θ_{P;b}[R2 ↦ Nat]`, the annotation's type. -/
noncomputable abbrev Θ2 : Theta := Function.update (programTheta P b) rR2 (some tNat)

theorem theta2_iff {R : Region} {τ : Ty} : Θ2 R = some τ ↔ IsReg2 R ∧ τ = tNat := by
  by_cases h : R = rR2
  · subst h; simp [Θ2, IsReg2, eq_comm]
  · simp [Θ2, theta_iff, h, IsReg, IsReg2]

/-- `R2 ↦ Nat` holds in the body's `Θ2`, not in `Θ_{P;b}`. -/
theorem hΘ2 : Θ2 rR2 = some tNat := theta2_iff.2 ⟨.inr (.inl rfl), rfl⟩
theorem hΘ2R : Θ2 rR = some tNat := theta2_iff.2 ⟨.inl rfl, rfl⟩

theorem hΘf : programTheta P b rRf = none := by
  unfold programTheta
  split_ifs with h
  · obtain ⟨τ, h⟩ := h
    rcases (brel_iff.1 h).1 with h | h <;> simp [rRf, rR, rR0] at h
  · rfl

theorem regPath_iff {R : Region} {π : Path} :
    RegPath decls (programTheta P b) R π ↔ IsReg R ∧ π = [] := by
  simp [RegPath, theta_iff, pathOf_iff]

theorem inDesc_iff {R : Region} {π π' : Path} :
    InDesc decls (programTheta P b) R π π' ↔ IsReg R ∧ π = [] ∧ π' = [] := by
  constructor
  · rintro ⟨τR, τp, πc, h1, h2, h3, rfl⟩
    obtain ⟨hR, rfl⟩ := theta_iff.1 h1
    obtain ⟨rfl, rfl⟩ := typeAt_iff.1 h2
    obtain rfl := (pathOf_iff _).1 h3
    exact ⟨hR, rfl, rfl⟩
  · rintro ⟨hR, rfl, rfl⟩
    exact ⟨tNat, tNat, [], theta_iff.2 ⟨hR, rfl⟩, .nil _, .nil _, rfl⟩

theorem hdecl : DeclaredAnnotations P b := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [P, main, mainStart, mainLet, fd, fbody, fInner, Expr.letregions]
    exact ⟨_, List.mem_singleton_self _, rfl⟩
  · simp [P, main, mainStart, mainLet, fd, fbody, fInner, Expr.starts, LocExpr.starts]
    exact ⟨_, List.mem_singleton_self _, rfl⟩
  · simp [P, fd, scheme]; exact ⟨_, List.mem_singleton_self _, rfl⟩
  · exact ⟨_, List.mem_singleton_self _, rfl⟩

theorem hsb : SinglyBound P.main P.funs b.L b.R := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro ab hab
    simp [P, main, mainStart, mainLet, Expr.atomBinders] at hab
    subst hab
    decide
  · intro rb hrb
    simp [P, main, mainStart, mainLet, Expr.regionBinders] at hrb
    subst hrb
    decide
  · intro i hi
    simp at hi; subst hi
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha
      simp [FunDecl.boundAtoms, fd, scheme, fbody, fInner, Expr.atomBinders] at ha
      rcases ha with rfl | rfl <;>
        exact ⟨by decide, fun j hj hne => absurd (by simpa using hj) hne⟩
    · intro r hr
      simp [FunDecl.boundRegions, fd, scheme, fbody, fInner, Expr.regionBinders] at hr
      subst hr
      exact ⟨by decide, fun j hj hne => absurd (by simpa using hj) hne⟩
    · intro ab hab
      simp [fd, fbody, fInner, Expr.atomBinders] at hab
      subst hab
      exact (by decide : fd.atoms.count aL1 = fInner.atoms.count aL1 + 1)
    · intro rb hrb
      simp [fd, fbody, fInner, Expr.regionBinders] at hrb

theorem hzero : IsZeroCursor P.decls b.τ c0 :=
  .mk _ _ (fun _ => tNat) (fun κ => by simpa using not_inFac κ : ∀ κ, _ ↔ InFac decls tNat κ)
    (by simp) (by simp)

attribute [local simp] inDesc_iff regPath_iff regPath_update inDesc_update typeAt_iff pathOf_iff
  theta_iff hΘ hΘ0

local macro "wsimp" : tactic => `(tactic| simp [ρ0, Loc.root, rootFamily, bootA, constFam,
  famDescUpdate, AEnv.set, AEnv.start, AEnv.insertUnstarted, AEnv.remove, Function.update_apply,
  InFieldLinks,
  LocExpr.IsAdvField, aL, aL5, aL1, aL0, rR, rR2, rR0, IsReg, IsReg2, Θ2, Pos.extend, Loc.mk.injEq,
  Pos.mk.injEq, AObs, AtomFreshEnvs, RegionFreshEnvs, TEnv.atoms, TEnv.regions, LocSet.atoms,
  LocSet.regions, CEnv.atoms, CEnv.regions, AEnv.atoms, AEnv.regionsOcc, locAtoms, locRegions,
  LocExpr.locs, LocExpr.bareRegions, fd, scheme, paramEnv])


/-! ### T-FunctionDef for `sz` -/

/-- The three family updates the body makes at `R0`: `L1` (advanceTags), `L1`
(`Z`), then `L0` (`S`). -/
noncomputable def F1 : Path → Option Atom :=
  famDescUpdate decls (programTheta P b) (constFam decls (programTheta P b) rR0 aL0) rR0 [] aL1
noncomputable def F2 : Path → Option Atom := famDescUpdate decls (programTheta P b) F1 rR0 [] aL1
noncomputable def F3 : Path → Option Atom := famDescUpdate decls (programTheta P b) F2 rR0 [] aL0

/-- The body's output allocation environment, before it is folded back. -/
noncomputable def Aout : AEnv :=
  AEnv.set (AEnv.set (AEnv.set (bootA decls (programTheta P b) rR0 aL0) rR0 (.started F1)) rR0
    (.started F2)) rR0 (.started F3)

/-- The final `S` write restores `{R0 ↦ F_L0}`. -/
theorem Aout_eq : Aout = bootA decls (programTheta P b) rR0 aL0 := by
  funext R
  by_cases h : R = rR0
  · subst h
    simp only [Aout, AEnv.set, Function.update_self, bootA, ite_true]
    congr 2
    funext π
    by_cases hπ : π = [] <;> simp [F3, F2, F1, famDescUpdate, constFam, IsReg, hπ]
  · simp [Aout, AEnv.set, bootA, h]

/-- Transport a derivation along an equation of its output allocation environment. -/
def castA' {DD : Decls} {FD : List FunDecl} {Θ : Theta} {Γ : TEnv} {Sg : LocSet} {C : CEnv}
    {A A₁ A₂ : AEnv} {N U N' U' : LocSet} {e : Expr} {t : LTy} (h : A₁ = A₂)
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A₁, N', U', e, t⟩) :
    HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A₂, N', U', e, t⟩ := h ▸ D

/-- The body derivation, before `A'` is folded back to `bootA`. -/
noncomputable def bodyDeriv : Σ' (N' U' : LocSet), HasType P.decls P.funs (programTheta P b)
    ⟨paramEnv fd.params fd.scheme.args,
      {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2},
      fun _ => none,
      bootA P.decls (programTheta P b) fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom,
      rootFamily P.decls (programTheta P b) fd.scheme.res.loc.atom fd.scheme.res.loc.pos.region,
      ∅, Aout, N', U', fd.body, fd.scheme.res⟩ :=
  ⟨_, _, HasType.tAdvTags _ _ _ _ _ _ _ _ _ aL1 aL0 aL0 ⟨rR0, []⟩ kS tNat tNat [tNat]
    (constFam decls (programTheta P b) rR0 aL0) fInner ⟨tNat, Loc.root aL0 rR0⟩
    (by wsimp) (by wsimp) hΘ0 (.nil _) inC_S (by decide)
    ⟨rfl, by simp [InFieldLinks], 0, fun _ => aL0, rfl, rfl, fun i h1 h2 => absurd h2 (by omega)⟩
    ⟨by omega, rfl, fun _ => aL0, rfl, rfl, fun k h1 h2 => absurd h2 (by simp; omega)⟩
    (fun κ π' h => absurd ((pathOf_iff _).1 h) (by simp))
    (by
      refine ⟨by wsimp, by wsimp, by wsimp, ?_, ?_, by wsimp⟩
      · rintro ⟨R, F, π, hA, hF⟩
        unfold bootA at hA
        split_ifs at hA
        cases hA
        unfold constFam at hF
        split_ifs at hF
        simp [fd, scheme, Loc.root, aL0, aL1] at hF
      · rintro ⟨l, hl, he⟩
        simp [rootFamily] at hl
        rw [hl.1] at he
        simp [fd, scheme, Loc.root, aL0, aL1] at he)
    (by wsimp) (by wsimp) (by wsimp)
    (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vx tNat (Loc.root aL1 rR0) _ _ _
      (HasType.tData _ _ _ _ _ _ kZ aL1 ⟨rR0, []⟩ [] tNat tNat [] (fun _ => aL1) (fun _ => aL1) F1
        inC_Z hΘ0 (.nil _) rfl rfl
        (fun j h1 h2 => absurd h2 (by simp; omega))
        (fun h => absurd h (by simp))
        (fun k h1 h2 => absurd h2 (by simp; omega))
        (by wsimp) (by wsimp)
        (fun j h1 h2 => absurd h2 (by simp; omega))
        (fun π' h hne => absurd ((pathOf_iff _).1 h) hne)
        ⟨fun h => absurd h (by simp), fun _ => ⟨by wsimp, by wsimp⟩⟩
        (fun j h1 h2 => absurd h2 (by simp; omega))
        (fun t ht => absurd ht (by simp))
        (by (try unfold F1); wsimp)
        (fun j => absurd j.2 (by simp))
        (fun t => absurd t.2 (by simp)))
      (HasType.tData _ _ _ _ _ _ kS aL0 ⟨rR0, []⟩ [.var vx] tNat tNat [tNat] (fun _ => aL0)
        (fun _ => aL1) F2
        inC_S hΘ0 (.nil _) rfl rfl
        (fun j h1 h2 => absurd h2 (by simp; omega))
        (fun _ => by wsimp)
        (fun k h1 h2 => absurd h2 (by simp; omega))
        (by wsimp) (by wsimp)
        (fun j h1 h2 => absurd h2 (by simp; omega))
        (fun π' h hne => absurd ((pathOf_iff _).1 h) hne)
        ⟨fun _ => by wsimp, fun h => absurd h (by simp)⟩
        (fun j h1 h2 => absurd h2 (by simp; omega))
        (fun t ht => by wsimp)
        (by (try unfold F2 F1); wsimp)
        (fun j => absurd j.2 (by simp))
        (fun t => match t with
          | ⟨0, _⟩ => HasType.tVar _ _ _ _ _ _ vx tNat tNat (Loc.root aL1 rR0) (by simp)
                (by simp) hΘ0 (.nil _)
          | ⟨n + 1, h⟩ => absurd h (by simp))))⟩

noncomputable def funOkF : FunOk P.decls P.funs (programTheta P b) fd :=
  FunOk.tFun fd bodyDeriv.1 bodyDeriv.2.1
    ⟨rfl, rfl, fun i hi _ _ => absurd hi (by simp [fd]), fun _ => rfl⟩
    (by decide) (by simp [fd])
    (castA' Aout_eq bodyDeriv.2.2)
    (by
      ext ⟨a, r, p⟩
      simp [bodyDeriv, fd, scheme, rootFamily, Loc.root, IsReg]
      intros; subst_vars; simp [aL0])
    (by
      ext ⟨a, r, p⟩
      simp [bodyDeriv, fd, scheme, Loc.root])
    ⟨_, by first | exact hΘ0 | exact hΘ | exact hΘ1 | exact hΘ3 | exact hΘ3'⟩


/-! ### The T-Program derivation -/

theorem hfun : FunctionLookup P.funs vf scheme [] fbody :=
  ⟨fd, List.mem_singleton_self _, rfl, rfl, rfl, rfl, fun _ h _ => List.mem_singleton.1 h⟩

theorem hshape : scheme.Shaped 0 :=
  ⟨rfl, rfl, fun i hi _ _ => absurd hi (by omega), fun _ => rfl⟩

/-- T-App's consistency premise at a one-location call. -/
theorem hcons_one (l : Loc) : ∀ i κ (_hi : i < scheme.quant.length) (_hκ : κ < scheme.quant.length)
    (hi' : i < [l].length) (hκ' : κ < [l].length),
    scheme.quant[i].2 = scheme.quant[κ].2 → [l][i].pos = [l][κ].pos := by
  intro i κ hi hκ _ _ _
  simp [scheme] at hi hκ; subst hi; subst hκ; rfl

theorem hprog : ∃ A' N' U', Nonempty
    (ProgType (programTheta P b) P b.R b.L A' N' U' ⟨tNat, Loc.root aL rR⟩) := by
  refine ⟨_, _, _, ⟨ProgType.tProg _ _ _ _ tNat wfDecl
    (fun i => match i with | ⟨0, _⟩ => funOkF | ⟨n + 1, h⟩ => absurd h (by simp)) (by simp [fd])
    ⟨by simp [fd, fbody, fInner, Expr.locvals, Val.locvals],
      by simp [main, mainStart, mainLet, Expr.locvals]⟩ hΘ
    (HasType.tRegion _ _ _ _ _ _ _ _ _ rR2 tNat mainStart ⟨tNat, Loc.root aL rR⟩ hΘ2_none ?hfreshR
      (HasType.tStart _ _ _ _ _ _ _ _ _ aL5 rR2 tNat mainLet ⟨tNat, Loc.root aL rR⟩
        ?hAphi hΘ2 ?hfresh5 ?hN5 (by wsimp)
        (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ va tNat (Loc.root aL5 rR2) _ _ _
          (HasType.tApp _ _ _ _ _ _ vf scheme [] fbody [Loc.root aL5 rR2] [] (Loc.root aL5 rR2)
            tNat hfun hshape rfl (hcons_one _) rfl hΘ2 (.nil _)
            (by wsimp) (by wsimp) (by wsimp)
            (fun πc h hne => absurd ((pathOf_iff _).1 h) hne)
            (fun πc h hne => absurd ((pathOf_iff _).1 h) hne)
            (fun πc h hne => absurd ((pathOf_iff _).1 h) hne)
            (fun i => absurd i.2 (by simp)))
          (HasType.tApp _ _ _ _ _ _ vf scheme [] fbody [Loc.root aL rR] [] (Loc.root aL rR)
            tNat hfun hshape rfl (hcons_one _) rfl hΘ2R (.nil _)
            (by wsimp) (by wsimp) (by wsimp)
            (fun πc h hne => absurd ((pathOf_iff _).1 h) hne)
            (fun πc h hne => absurd ((pathOf_iff _).1 h) hne)
            (fun πc h hne => absurd ((pathOf_iff _).1 h) hne)
            (fun i => absurd i.2 (by simp)))))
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
  case hdisch => ext ⟨a, r, p⟩; wsimp; intro h1 h2 h3; simp [h1, h2, h3]
  case hroot => wsimp
  case hNR =>
    wsimp
    rintro ⟨a, ⟨r, p⟩⟩ (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) hne1 hne2 <;> simp_all
  case hUR => wsimp

theorem typable : Typable P b := by
  obtain ⟨A', N', U', h⟩ := hprog
  exact ⟨A', N', U', _, h⟩

theorem admitted : Admitted P b := ⟨hcons, hdecl, hsb, typable⟩


/-! ### The run: thirteen steps -/

theorem ms_cons {DD : Decls} {FD : List FunDecl} {Θ Θ₁ Θ₂ : Theta} {S S₁ S₂ : Store}
    {M M₁ M₂ : MEnv} {e e₁ e₁' e₂ : Expr} (h : Nonempty (Step DD FD Θ S M e Θ₁ S₁ M₁ e₁))
    (he : e₁ = e₁') (r : MultiStep DD FD Θ₁ S₁ M₁ e₁' Θ₂ S₂ M₂ e₂) :
    MultiStep DD FD Θ S M e Θ₂ S₂ M₂ e₂ := by
  subst he; obtain ⟨h⟩ := h; exact .step _ _ _ _ _ _ _ _ _ _ _ _ h r

/-- `ms_cons`, counting the step. -/
theorem ns_cons {DD : Decls} {FD : List FunDecl} {k : ℕ} {Θ Θ₁ Θ₂ : Theta} {S S₁ S₂ : Store}
    {M M₁ M₂ : MEnv} {e e₁ e₁' e₂ : Expr} (h : Nonempty (Step DD FD Θ S M e Θ₁ S₁ M₁ e₁))
    (he : e₁ = e₁') (r : SoCal.Exec.NSteps DD FD k Θ₁ S₁ M₁ e₁' Θ₂ S₂ M₂ e₂) :
    SoCal.Exec.NSteps DD FD (k + 1) Θ S M e Θ₂ S₂ M₂ e₂ := by
  subst he; exact .succ h r

/-- `Θ_{P;b}` after D-LetRegion: `Rf ↦ Nat` added. -/
noncomputable def Θ1 : Theta := Function.update (programTheta P b) rRf (some tNat)

theorem hΘ1f : Θ1 rRf = some tNat := by simp [Θ1]
theorem hΘ1R : Θ1 rR = some tNat := by simp [Θ1, rR, rRf, IsReg]

/-- The body `sz` freshened with the supply `⟨[A], [], [X]⟩`: `L1 ↦ A`, `x ↦ X`. -/
def fz (A : Atom) (X : Var) : Expr :=
  .letloc ⟨A, ⟨rR0, []⟩⟩ (.advTags (Loc.root aL0 rR0) kS)
    (.letE X ⟨tNat, ⟨A, ⟨rR0, []⟩⟩⟩ (.datacon kZ ⟨A, ⟨rR0, []⟩⟩ [])
      (.datacon kS (Loc.root aL0 rR0) [.var X]))

/-- `fz A X` after D-App's `σ = [L0^R0 ↦ l]` (no arguments to substitute). -/
def gz (A : Atom) (X : Var) (l : Loc) : Expr :=
  .letloc ⟨A, l.pos⟩ (.advTags l kS)
    (.letE X ⟨tNat, ⟨A, l.pos⟩⟩ (.datacon kZ ⟨A, l.pos⟩ []) (.datacon kS l [.var X]))

theorem freshen_body (A : Atom) (X : Var) :
    freshenE Ren.id ⟨[A], [], [X]⟩ fbody = some (fz A X, ⟨[], [], []⟩) := by
  simp [freshenE, fbody, fInner, fz, Supply.takeAtom, Supply.takeVar, Ren.loc, Ren.lty, Ren.val,
    Ren.locExpr, Ren.id, LocExpr.mapLocs, Loc.root, bind, Option.bind,
    aL0, aL1]

theorem subst_body (A : Atom) (X : Var) (l : Loc) (hA : A ≠ aL0) :
    (LocSubst.expr ⟨scheme.quant, [l]⟩ (fz A X)).substVec [] [] = gz A X l := by
  simp [LocSubst.expr, fz, gz, Expr.mapLocs, LocSubst.loc, LocSubst.targetPos, LocSubst.pairs,
    LocSubst.atomMap, LocExpr.mapLocs, LTy.mapLoc, Val.mapLocs, Pos.extend, scheme, Loc.root,
    Expr.substVec, Expr.substV, Val.substV, vecSubst, dropVars, rangeVars, renameBinders,
    overlay, Expr.freeVars, Val.vars, hA.symm]

/-- The initial location map `{L^R ↦ c₀}`. -/
def M0 : MEnv := initM b c0
/-- After D-LetLoc-Start with fresh atom `Lf`. -/
def M1 : MEnv := Function.update M0 (Loc.root aLf rRf) (some c0)
/-- After the first call's D-LetLoc-Advance-Tags, fresh atom `B1`. -/
def M2 : MEnv := Function.update M1 (Loc.root aB1 rRf) (some c0.tagNext)
/-- After the second call's D-LetLoc-Advance-Tags, fresh atom `B2`. -/
def M3 : MEnv := Function.update M2 (Loc.root aB2 rR) (some c0.tagNext)

def S1 : Store := [(⟨⟨rRf, []⟩, 1⟩, kZ)]
def S2 : Store := S1 ++ [(⟨⟨rRf, []⟩, 0⟩, kS)]
def S3 : Store := S2 ++ [(⟨ρ0, 1⟩, kZ)]
def SFin : Store := S3 ++ [(⟨ρ0, 0⟩, kS)]
def eFin : Expr := .val (.locval (Loc.root aL rR))

theorem notin_update {M : MEnv} {l : Loc} {c : Cursor} {a : Atom} (hM : a ∉ M.atoms)
    (ha : a ≠ l.atom) : a ∉ MEnv.atoms (Function.update M l (some c)) := by
  rintro ⟨l', hl, he⟩
  by_cases h : l' = l
  · subst h; exact ha he.symm
  · simp only [Function.update_of_ne h] at hl; exact hM ⟨l', hl, he⟩

theorem notin_M0_atoms {a : Atom} (ha : a ≠ aL) : a ∉ M0.atoms := by
  rintro ⟨l, hl, he⟩
  by_cases h : l = Loc.root aL rR
  · subst h; exact ha he.symm
  · simp [M0, initM, Function.update_of_ne h] at hl

theorem notin_M0_regions {R : Region} (hR : R ≠ rR) : R ∉ M0.regions := by
  rintro ⟨l, hl, he⟩
  by_cases h : l = Loc.root aL rR
  · subst h; exact hR he.symm
  · simp [M0, initM, Function.update_of_ne h] at hl

theorem notin_M1 {a : Atom} (h1 : a ≠ aL) (h2 : a ≠ aLf) : a ∉ M1.atoms :=
  notin_update (l := Loc.root aLf rRf) (notin_M0_atoms h1) h2

theorem notin_M2 {a : Atom} (h1 : a ≠ aL) (h2 : a ≠ aLf) (h3 : a ≠ aB1) : a ∉ M2.atoms :=
  notin_update (l := Loc.root aB1 rRf) (notin_M1 h1 h2) h3

theorem mres (M : MEnv) (a : Atom) (R : Region) (c : Cursor) (hM : M (Loc.root a R) = some c)
    (hR : Θ1 R = some tNat) : MRes decls Θ1 M (Loc.root a R) c :=
  ⟨[], [], tNat, tNat, c, hM, rfl, hR, .nil _, .nil _, rfl⟩

/-- The context `let a : Nat@Lf^Rf = [] in sz [L^R] []` of the first call. -/
def Ea : Ctx := .letC va ⟨tNat, Loc.root aLf rRf⟩ .hole (.app vf [Loc.root aL rR] [])

/-- The run, in exactly 13 steps. -/
theorem run_steps : SoCal.Exec.NSteps P.decls P.funs 13 (programTheta P b) [] (initM b c0) P.main
    Θ1 SFin M3 eFin := by
  -- 1. D-LetRegion, fresh region `Rf`
  refine ns_cons ⟨Step.ctx .hole _ _ _ main _ _ _ _
    (BStep.letRegion (programTheta P b) [] M0 rR2 tNat mainStart rRf
      ⟨by simp [Store.regions], notin_M0_regions (by decide), by decide, by decide, hΘf⟩ (by open_region))⟩
    (e₁' := .letloc (Loc.root aL5 rRf) (.start rRf tNat)
      (.letE va ⟨tNat, Loc.root aL5 rRf⟩ (.app vf [Loc.root aL5 rRf] [])
        (.app vf [Loc.root aL rR] [])))
    (by simp [Ctx.fill, RegRen.expr, mainStart, mainLet, Expr.mapLocs, RegRen.loc,
      RegRen.pos, Region.rename, LocExpr.mapLocs, LTy.mapLoc, Loc.root, rR, rR2, rRf, vf]) ?_
  -- 2. D-LetLoc-Start, fresh atom `Lf`
  refine ns_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _
    (BStep.letLocStart Θ1 [] M0 aL5 rRf tNat _ aLf c0 hΘ1f hzero
      ⟨notin_M0_atoms (by decide), by decide, by decide⟩ (by open_atom))⟩
    (e₁' := Ea.fill (.app vf [Loc.root aLf rRf] []))
    (by simp [Ctx.fill, Ea, AtomRen.expr, Expr.mapLocs, AtomRen.loc, Loc.mapAtom, Atom.rename,
      Loc.root, LTy.mapLoc, aL, aL5, aLf]) ?_
  -- 3. D-App (first call), supply `⟨[A1], [], [X1]⟩`, `σ = [L0^R0 ↦ Lf^Rf]`
  refine ns_cons ⟨Step.ctx Ea _ _ _ _ _ _ _ _
    (BStep.app Θ1 [] M1 vf [Loc.root aLf rRf] [] scheme [] fbody (fz aA1 vX1)
      ⟨[aA1], [], [vX1]⟩ ⟨[], [], []⟩ hfun hshape rfl rfl (hcons_one _)
      ⟨List.nodup_singleton _, List.nodup_nil, List.nodup_singleton _,
        by simp; exact ⟨notin_M1 (by decide) (by decide), by decide, by decide⟩, by simp,
        by simp; exact ⟨by decide, by decide⟩⟩
      (freshen_body _ _) (by decide) (by decide) (by decide))⟩
    (e₁' := Ea.fill (gz aA1 vX1 (Loc.root aLf rRf)))
    (by rw [subst_body _ _ _ (by decide)]) ?_
  -- 4. D-LetLoc-Advance-Tags, fresh atom `B1`
  refine ns_cons ⟨Step.ctx Ea _ _ _ _ _ _ _ _
    (BStep.letLocTags Θ1 [] M1 aA1 aLf ⟨rRf, []⟩ kS _ aB1 c0
      (mres M1 aLf rRf c0 (by simp [M1]) hΘ1f)
      ⟨notin_M1 (by decide) (by decide), by decide, by decide⟩ (by open_atom))⟩
    (e₁' := Ea.fill (.letE vX1 ⟨tNat, Loc.root aB1 rRf⟩ (.datacon kZ (Loc.root aB1 rRf) [])
      (.datacon kS (Loc.root aLf rRf) [.var vX1])))
    (by simp [AtomRen.expr, Expr.mapLocs, AtomRen.loc, Loc.mapAtom, Atom.rename,
      Loc.root, LTy.mapLoc, Val.mapLocs, aLf, aA1, aB1]) ?_
  -- 5. D-DataConstructor `Z` at `B1^Rf` (cell 1), under `let X1` and `let a`
  refine ns_cons ⟨Step.ctx (.letC va ⟨tNat, Loc.root aLf rRf⟩
      (.letC vX1 ⟨tNat, Loc.root aB1 rRf⟩ .hole (.datacon kS (Loc.root aLf rRf) [.var vX1]))
      (.app vf [Loc.root aL rR] [])) _ _ _
    (.datacon kZ (Loc.root aB1 rRf) []) _ _ _ _
    (BStep.dataCon Θ1 [] M2 kZ (Loc.root aB1 rRf) [] 1 (fun _ => none)
      (mres M2 aB1 rRf _ (by simp [M2]; rfl) hΘ1f))⟩
    rfl ?_
  -- 6. D-Let-Val for `X1`
  refine ns_cons ⟨Step.ctx Ea _ _ _ _ _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))⟩
    (e₁' := Ea.fill (.datacon kS (Loc.root aLf rRf) [.locval (Loc.root aB1 rRf)]))
    (by simp [Expr.subst1, Expr.substV, Val.substV, vecSubst]) ?_
  -- 7. D-DataConstructor `S` at `Lf^Rf` (cell 0), under `let a`
  refine ns_cons ⟨Step.ctx Ea _ _ _ _ _ _ _ _
    (BStep.dataCon Θ1 S1 M2 kS (Loc.root aLf rRf) _ 0 (fun _ => none)
      (mres M2 aLf rRf c0 (by simp [M2, M1, Loc.root, aLf, aB1]) hΘ1f))⟩
    rfl ?_
  -- 8. D-Let-Val for `a`
  refine ns_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))⟩
    (e₁' := .app vf [Loc.root aL rR] [])
    (by simp [Ctx.fill, Expr.subst1, Expr.substV]) ?_
  -- 9. D-App (second call), supply `⟨[A2], [], [X2]⟩`, `σ = [L0^R0 ↦ L^R]`
  refine ns_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _
    (BStep.app Θ1 S2 M2 vf [Loc.root aL rR] [] scheme [] fbody (fz aA2 vX2)
      ⟨[aA2], [], [vX2]⟩ ⟨[], [], []⟩ hfun hshape rfl rfl (hcons_one _)
      ⟨List.nodup_singleton _, List.nodup_nil, List.nodup_singleton _,
        by simp; exact ⟨notin_M2 (by decide) (by decide) (by decide), by decide, by decide⟩,
        by simp, by simp; exact ⟨by decide, by decide⟩⟩
      (freshen_body _ _) (by decide) (by decide) (by decide))⟩
    (e₁' := gz aA2 vX2 (Loc.root aL rR))
    (by rw [Ctx.fill, subst_body _ _ _ (by decide)]) ?_
  -- 10. D-LetLoc-Advance-Tags, fresh atom `B2`
  refine ns_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _
    (BStep.letLocTags Θ1 S2 M2 aA2 aL ⟨rR, []⟩ kS _ aB2 c0
      (mres M2 aL rR c0 (by simp [M2, M1, M0, initM, Loc.root, aL, aLf, aB1]) hΘ1R)
      ⟨notin_M2 (by decide) (by decide) (by decide), by decide, by decide⟩ (by open_atom))⟩
    (e₁' := .letE vX2 ⟨tNat, Loc.root aB2 rR⟩ (.datacon kZ (Loc.root aB2 rR) [])
      (.datacon kS (Loc.root aL rR) [.var vX2]))
    (by simp [Ctx.fill, AtomRen.expr, Expr.mapLocs, AtomRen.loc, Loc.mapAtom, Atom.rename,
      Loc.root, LTy.mapLoc, Val.mapLocs, aL, aA2, aB2]) ?_
  -- 11. D-DataConstructor `Z` at `B2^R` (cell 1), under `let X2`
  refine ns_cons ⟨Step.ctx
      (.letC vX2 ⟨tNat, Loc.root aB2 rR⟩ .hole (.datacon kS (Loc.root aL rR) [.var vX2])) _ _ _
    (.datacon kZ (Loc.root aB2 rR) []) _ _ _ _
    (BStep.dataCon Θ1 S2 M3 kZ (Loc.root aB2 rR) [] 1 (fun _ => none)
      (mres M3 aB2 rR _ (by simp [M3]; rfl) hΘ1R))⟩
    rfl ?_
  -- 12. D-Let-Val for `X2`
  refine ns_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))⟩
    (e₁' := .datacon kS (Loc.root aL rR) [.locval (Loc.root aB2 rR)])
    (by simp [Ctx.fill, Expr.subst1, Expr.substV, Val.substV, vecSubst]) ?_
  -- 13. D-DataConstructor `S` at `L^R` (cell 0)
  exact ns_cons ⟨Step.ctx .hole _ _ _ (.datacon kS (Loc.root aL rR) [.locval (Loc.root aB2 rR)])
    _ _ _ _
    (BStep.dataCon Θ1 S3 M3 kS (Loc.root aL rR) _ 0 (fun _ => none)
      (mres M3 aL rR c0 (by simp [M3, M2, M1, M0, initM, Loc.root, aL, aLf, aB1, aB2]) hΘ1R))⟩
    rfl (.zero _ _ _ _)

theorem run : MultiStep P.decls P.funs (programTheta P b) [] (initM b c0) P.main
    Θ1 SFin M3 eFin :=
  run_steps.multi


/-! ### Freshness at the second call -/

/-- At the second call, a supply naming `B1` (the atom the first call's
`letloc` left in `M`) is not fit for Freshen: it is not fresh for `M`. -/
theorem second_call_rejects_live_atom :
    ¬ Supply.FreshFor P.funs Θ1 S2 M2 (.app vf [Loc.root aL rR] []) ⟨[aB1], [], [vX2]⟩ := by
  rintro ⟨-, -, -, ha, -, -⟩
  exact (ha aB1 (List.mem_singleton_self _)).1 ⟨Loc.root aB1 rRf, by simp [M2], rfl⟩

/-- Freshness is read against the current configuration only: the first
call's supply names `A1`, `X1` (renamed away by D-LetLoc-Advance-Tags and
substituted away by D-Let-Val) are fit again at the second call. -/
theorem second_call_may_reuse_dead_names :
    Supply.FreshFor P.funs Θ1 S2 M2 (.app vf [Loc.root aL rR] []) ⟨[aA1], [], [vX1]⟩ :=
  ⟨List.nodup_singleton _, List.nodup_nil, List.nodup_singleton _,
    by simp; exact ⟨notin_M2 (by decide) (by decide) (by decide), by decide, by decide⟩,
    by simp, by simp; exact ⟨by decide, by decide⟩⟩

/-! ### The final store and the values read back -/

/-- The final store: each call wrote `Z` at cell 1, then `S` at cell 0, of its
output position (`Rf.ε`, then `R.ε`). -/
theorem final_store : SFin =
    [(⟨⟨rRf, []⟩, 1⟩, kZ), (⟨⟨rRf, []⟩, 0⟩, kS), (⟨⟨rR, []⟩, 1⟩, kZ), (⟨⟨rR, []⟩, 0⟩, kS)] := rfl

theorem isCursor (i : ℕ) : IsCursor decls tNat (.mk i fun _ => none) :=
  .mk _ _ _ (fun _ => tNat) (fun κ => by simpa using not_inFac κ) (by simp) (by simp)

/-- The traversal of the `Z` at cell 1 of `ρ`. -/
def vwfZ (S : Store) (ρ : Pos) (hread : Holds S ρ 1 kZ) :
    VWF decls S ρ (.mk 1 fun _ => none) tNat (.mk 2 fun _ => none) :=
  VWF.data ρ 1 (fun _ => none) tNat kZ [] 0 0 (fun _ => .mk 1 fun _ => none)
    (fun j => j.elim0) (fun j => j.elim0) (fun _ => .mk 2 fun _ => none) (isCursor 1) hread inC_Z
    rfl rfl rfl (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) rfl (fun k => k.elim0)

/-- The traversal of `S(Z)` from the zero cursor at `ρ`: `S` at cell 0, its
self field the `Z` at cell 1. -/
def vwfSZ (S : Store) (ρ : Pos) (hS : Holds S ρ 0 kS) (hZ : Holds S ρ 1 kZ) :
    VWF decls S ρ c0 tNat (.mk 2 fun _ => none) :=
  VWF.data ρ 0 (fun _ => none) tNat kS [tNat] 0 1 (fun _ => c0)
    (fun j => j.elim0) (fun j => j.elim0) (fun k => .mk (k.1 + 1) fun _ => none) (isCursor 0)
    hS inC_S nf_S.symm rfl rfl (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) rfl
    (fun k => match k with | ⟨0, _⟩ => vwfZ S ρ hZ)

/-- The first call's value, at `Rf.ε`. -/
def vwfFirst : VWF decls SFin ⟨rRf, []⟩ c0 tNat (.mk 2 fun _ => none) :=
  vwfSZ SFin ⟨rRf, []⟩ ⟨1, rfl⟩ ⟨0, rfl⟩

/-- The second call's value, the main result, at `R.ε`. -/
def vwfResult : VWF decls SFin ρ0 c0 tNat (.mk 2 fun _ => none) :=
  vwfSZ SFin ρ0 ⟨3, rfl⟩ ⟨2, rfl⟩

theorem result_reads : Nonempty (VWF decls SFin ρ0 c0 tNat (.mk 2 fun _ => none)) ∧
    Nonempty (VWF decls SFin ⟨rRf, []⟩ c0 tNat (.mk 2 fun _ => none)) :=
  ⟨⟨vwfResult⟩, ⟨vwfFirst⟩⟩

/-- Both traversals read `S` at cell 0 and `Z` at cell 1 of their position:
each call built `S(Z)`. -/
theorem result_tags :
    vwfResult.reads = {⟨ρ0, 0⟩, ⟨ρ0, 1⟩} ∧ vwfFirst.reads = {⟨⟨rRf, []⟩, 0⟩, ⟨⟨rRf, []⟩, 1⟩} ∧
      Holds SFin ρ0 0 kS ∧ Holds SFin ρ0 1 kZ ∧
      Holds SFin ⟨rRf, []⟩ 0 kS ∧ Holds SFin ⟨rRf, []⟩ 1 kZ := by
  refine ⟨?_, ?_, ⟨3, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩⟩ <;>
  · ext a
    simp [vwfResult, vwfFirst, vwfSZ, vwfZ, VWF.reads, Set.mem_iUnion, Fin.exists_fin_one]

/-! ### Type safety, instantiated -/

theorem safe_initial :
    CfgWF P.decls P.funs (programTheta P b) b [] (initM b c0) P.main tNat := by
  obtain ⟨A', N', U', ⟨Dp⟩⟩ := hprog
  exact (thm_type_safety hcons hdecl hsb Dp hzero (.refl _ _ _ _)).2.1

theorem safe_final : Theta.Ext (programTheta P b) Θ1 ∧
    CfgWF P.decls P.funs Θ1 b SFin M3 eFin tNat ∧ eFin.IsVal := by
  obtain ⟨A', N', U', ⟨Dp⟩⟩ := hprog
  have h := thm_type_safety hcons hdecl hsb Dp hzero run
  exact ⟨h.1, h.2.1, trivial⟩

/-! ### The catalog's claims

Each theorem below states one claim of `mechanization/examples/programs/L16.claims.json` in the
shape `SoCal.Examples.Claim` gives its kind; `SoCal.Examples.Programs.Claims` (generated) checks it
against the claims file. Admission is `admitted` itself. -/

section claims

open SoCal.Exec

/-- Claim `L16.execution`: the run `run_steps` reaches `locval(L^R)` in exactly 13 steps; its final
store `SFin` (`final_store`) has 4 events in all, writes no address twice, has these events at `R`
(the bootstrap region; the others are at the fresh region `Rf` the run chose), and reads `S(Z)`
from `R.ε` (`vwfResult`): one final configuration. -/
theorem claim_execution : Claim.ExecStepsStore P b 13 4
    [(⟨⟨rR, []⟩, 1⟩, kZ), (⟨⟨rR, []⟩, 0⟩, kS)]
    (.node kS [.node kZ []]) :=
  ⟨c0, hzero, _, _, _, run_steps, rfl, rfl, by decide, _, vwfResult, rfl⟩

/-- Claim `L16.type-safety`: `thm_type_safety` from the initial configuration (`safe_initial`
and `safe_final` are its instances at the first and last configurations of `run`). -/
theorem claim_type_safety : Claim.TypeSafety P b := Claim.TypeSafety.of_admitted admitted hzero

end claims

end SoCal.Examples.Legal.L16
