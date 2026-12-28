/-
L12 (legal source program): a recursive copy of a unary natural (the
document's example ex-copy; Rocq `SoCal/Examples/Copy.v`).

Purpose. The first recursive function of the collection, and a probe of
recursion, Freshen and location instantiation. `copy` reads a `Nat` at its
input location `L1^R1` and writes a copy at its output location `L0^R0`; in
the `S` clause it reserves the tag cell (`advanceTags`) and calls itself on the
field, whose binder stands at the scrutinee's own position `R1` (the field is
self-recursive, so not factored), writing the field's copy at `L3^R0`. The
main expression builds `S Z` in a `letregion` and copies it to the bootstrap
location. It exercises T-FunctionDef with a recursive body (T-App reads
`copy`'s own scheme through `Function(copy)`; the derivation is not circular,
since T-App asks only the lookup, not `⊢fun copy`), T-Case with a binder,
T-LetRegion and T-LetLoc-Start in the main expression
(`R2 ∉ dom Θ_{P;b} = {R, R0, R1 ↦ Nat}`; T-LetRegion types the body at
`Θ_{P;b}[R2 ↦ Nat]`, `Θ2`, where the main expression's nodes, including the
T-App of `copy`, are typed, and masks `R2` out of its outputs); and, at run time,
D-LetRegion, D-LetLoc-Start, two D-App steps (Freshen renames the body's
binders `y, L2, L3, z` to fresh names each time, and the location
substitution sends `L1^R1, L0^R0` to the call's locations), and two D-Case
steps whose VWF traversals read the input.

Listing: generated from `mechanization/examples/programs/L12.program.json` on
`mechanization/examples/legal/L12-copy-nat.md` (atoms `L, L0, L1, L2, L3, L5, L6` = `aL, aL0,
aL1, aL2, aL3, aL5, aL6`; regions `R, R0, R1, R2` = `rR, rR0, rR1, rR2`; variables `copy, x, y,
z, w, m` = `vcopy, vx, vy, vz, vw, vm`).

Classification: legal source program. Proved: `Admitted P b`; a fifteen-step
run from `⟨Θ_{P;b}; ε; {L^R ↦ c₀}; e₀⟩` to `locval(L^R)` (its final region typing
environment `Θ_{P;b}` extended with the fresh region `Rf ↦ Nat`); the final store (`S Z` in `Rf`, its copy `S Z` in
`R`); the traversal of `Nat` from the zero cursor at `R.ε` reads `S` at
`R.ε[0]` and `Z` at `R.ε[1]`; `thm_type_safety` at the initial and final
configurations. Only this finite trace, for this input, is proved: `copy`
terminates on every input in fact, but termination in general is not a SoCal
theorem and is not claimed.
-/
import SoCal.Examples.CommonSafety
import SoCal.Examples.ClaimShapes
import SoCal.Examples.Programs.L12

namespace SoCal.Examples.Legal.L12

open SoCal SoCal.Examples

/-! ### Names and program

The program's symbols (`tNat`, `kZ`, `kS`, `rR` the bootstrap region, `rR0`/`rR1` `copy`'s output and
input regions, `rR2` the main expression's `letregion`, the atoms, `vcopy` and the variables) and its data
(`decls`, `scheme`, `bodyS`, `pats`, `body`, `fdCopy`, `main`, `P`, `b`) are generated from
`mechanization/examples/programs/L12.program.json` into `SoCal.Examples.Programs.L12`. -/

/-- The zero cursor of `Nat`. -/
def c0 : Cursor := .mk 0 fun _ => none

@[simp] theorem P_decls : P.decls = decls := rfl
@[simp] theorem P_funs : P.funs = [fdCopy] := rfl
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

/-- `B(P;b)`: the scheme regions and the bootstrap pair. `B(P;b)` has no
`letregion` family, so the local region `R2` is not among them. -/
theorem brel_iff {R : Region} {τ : Ty} :
    BRel P b R τ ↔ (R = rR ∨ R = rR0 ∨ R = rR1) ∧ τ = tNat := by
  simp [BRel, P, fdCopy, scheme, b, Loc.root]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  · rintro ⟨rfl | rfl | rfl, rfl⟩ <;> simp

theorem hcons : ConsistentAnnotations P b := by
  intro R τ₁ τ₂ h₁ h₂
  rw [(brel_iff.1 h₁).2, (brel_iff.1 h₂).2]

theorem hdecl : DeclaredAnnotations P b := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [P, main, fdCopy, body, pats, bodyS, Expr.letregions, Pat.listLetregions, Pat.letregions]
    exact ⟨_, List.mem_singleton_self _, rfl⟩
  · simp [P, main, fdCopy, body, pats, bodyS, Expr.starts, LocExpr.starts, Pat.listStarts,
      Pat.starts]
    exact ⟨_, List.mem_singleton_self _, rfl⟩
  · simp [P, fdCopy, scheme]; exact ⟨_, List.mem_singleton_self _, rfl⟩
  · exact ⟨_, List.mem_singleton_self _, rfl⟩

theorem hsb : SinglyBound P.main P.funs b.L b.R := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro ab hab
    simp [P, main, Expr.atomBinders] at hab
    rcases hab with rfl | rfl <;> decide
  · intro rb hrb
    simp [P, main, Expr.regionBinders] at hrb
    subst hrb; decide
  · intro i hi
    simp at hi; subst hi
    simp only [P_funs, List.getElem_singleton]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha
      simp [FunDecl.boundAtoms, fdCopy, scheme, body, pats, bodyS, Expr.atomBinders,
        Pat.listAtomBinders, Pat.atomBinders] at ha
      refine ⟨?_, fun j hj hne => absurd (by simpa using hj) hne⟩
      rcases ha with rfl | rfl | rfl | rfl <;> decide
    · intro r hr
      simp [FunDecl.boundRegions, fdCopy, scheme, body, pats, bodyS, Expr.regionBinders,
        Pat.listRegionBinders, Pat.regionBinders] at hr
      refine ⟨?_, fun j hj hne => absurd (by simpa using hj) hne⟩
      rcases hr with rfl | rfl <;> decide
    · intro ab hab
      simp [fdCopy, body, pats, bodyS, Expr.atomBinders, Pat.listAtomBinders,
        Pat.atomBinders] at hab
      rcases hab with rfl | rfl <;> decide
    · intro rb hrb
      simp [fdCopy, body, pats, bodyS, Expr.regionBinders, Pat.listRegionBinders,
        Pat.regionBinders] at hrb

/-- `Θ_{P;b} = {R, R0, R1 ↦ Nat}`. The local region `R2` is not in
`dom Θ_{P;b}` (T-LetRegion reads the body at `Θ_{P;b}[R2 ↦ Nat]`, `Θ2`). -/
theorem theta_iff {R : Region} {τ : Ty} :
    programTheta P b R = some τ ↔ (R = rR ∨ R = rR0 ∨ R = rR1) ∧ τ = tNat :=
  ⟨fun h => brel_iff.1 (brel_of_programTheta h), fun h => programTheta_of hcons (brel_iff.2 h)⟩

theorem hΘ : programTheta P b rR = some tNat := theta_iff.2 ⟨.inl rfl, rfl⟩
theorem hΘ0 : programTheta P b rR0 = some tNat := theta_iff.2 ⟨.inr (.inl rfl), rfl⟩
theorem hΘ1 : programTheta P b rR1 = some tNat := theta_iff.2 ⟨.inr (.inr rfl), rfl⟩

/-- `R2 ∉ dom Θ_{P;b}`: T-LetRegion's premise `Θ(R2) = none`. -/
theorem hΘ2_none : programTheta P b rR2 = none := by
  cases h : programTheta P b rR2 with
  | none => rfl
  | some τ => obtain ⟨hR, -⟩ := theta_iff.1 h; simp [rR, rR0, rR1, rR2] at hR

/-- `Θ` inside the `letregion`: `Θ_{P;b}[R2 ↦ Nat]`, the annotation's type. -/
noncomputable abbrev Θ2 : Theta := Function.update (programTheta P b) rR2 (some tNat)

theorem theta2_iff {R : Region} {τ : Ty} :
    Θ2 R = some τ ↔ (R = rR ∨ R = rR0 ∨ R = rR1 ∨ R = rR2) ∧ τ = tNat := by
  by_cases h : R = rR2
  · subst h; simp [Θ2, eq_comm]
  · simp [Θ2, theta_iff, h]

/-- `R2 ↦ Nat` holds in the body's `Θ2`, not in `Θ_{P;b}`. -/
theorem hΘ2 : Θ2 rR2 = some tNat := theta2_iff.2 ⟨.inr (.inr (.inr rfl)), rfl⟩
theorem hΘ2R : Θ2 rR = some tNat := theta2_iff.2 ⟨.inl rfl, rfl⟩

theorem hzero : IsZeroCursor P.decls b.τ c0 :=
  .mk _ _ (fun _ => tNat) (fun κ => by simpa using not_inFac κ : ∀ κ, _ ↔ InFac decls tNat κ)
    (by simp) (by simp)

/-! ### Facts about `Θ_{P;b}` -/

/-- The three regions of `dom Θ_{P;b}`. `R2` is not among them (it is in
`dom Θ2`, `InDom2`). -/
def InDom (R : Region) : Prop := R = rR ∨ R = rR0 ∨ R = rR1

/-- The four regions of `dom Θ2`. -/
def InDom2 (R : Region) : Prop := R = rR ∨ R = rR0 ∨ R = rR1 ∨ R = rR2

theorem regPath_iff {R : Region} {π : Path} :
    RegPath decls (programTheta P b) R π ↔ InDom R ∧ π = [] := by
  simp [RegPath, theta_iff, pathOf_iff, InDom]

theorem inDesc_iff {R : Region} {π π' : Path} :
    InDesc decls (programTheta P b) R π π' ↔ InDom R ∧ π = [] ∧ π' = [] := by
  constructor
  · rintro ⟨τR, τp, πc, h1, h2, h3, rfl⟩
    obtain ⟨hR, rfl⟩ := theta_iff.1 h1
    obtain ⟨rfl, rfl⟩ := typeAt_iff.1 h2
    obtain rfl := (pathOf_iff _).1 h3
    exact ⟨hR, rfl, rfl⟩
  · rintro ⟨hR, rfl, rfl⟩
    exact ⟨tNat, tNat, [], theta_iff.2 ⟨hR, rfl⟩, .nil _, .nil _, rfl⟩

@[simp] theorem inDom_R : InDom rR := .inl rfl
@[simp] theorem inDom_R0 : InDom rR0 := .inr (.inl rfl)
@[simp] theorem inDom_R1 : InDom rR1 := .inr (.inr rfl)

theorem regPath2_iff {R : Region} {π : Path} :
    RegPath decls Θ2 R π ↔ InDom2 R ∧ π = [] := by
  simp [RegPath, theta2_iff, pathOf_iff, InDom2]

theorem inDesc2_iff {R : Region} {π π' : Path} :
    InDesc decls Θ2 R π π' ↔ InDom2 R ∧ π = [] ∧ π' = [] := by
  constructor
  · rintro ⟨τR, τp, πc, h1, h2, h3, rfl⟩
    obtain ⟨hR, rfl⟩ := theta2_iff.1 h1
    obtain ⟨rfl, rfl⟩ := typeAt_iff.1 h2
    obtain rfl := (pathOf_iff _).1 h3
    exact ⟨hR, rfl, rfl⟩
  · rintro ⟨hR, rfl, rfl⟩
    exact ⟨tNat, tNat, [], theta2_iff.2 ⟨hR, rfl⟩, .nil _, .nil _, rfl⟩

attribute [local simp] regPath_iff inDesc_iff regPath_update inDesc_update typeAt_iff pathOf_iff
  hΘ hΘ0 hΘ1

/-- The one-entry family `[ε ↦ L]` every family at a region of `Θ_{P;b}` is. -/
theorem constFam_eq {R : Region} (hR : InDom R) (L : Atom) :
    constFam decls (programTheta P b) R L = fun π => if π = [] then some L else none := by
  funext π; simp [constFam, hR]

theorem fdu_eq {R : Region} (hR : InDom R) (F : Path → Option Atom) (L : Atom) :
    famDescUpdate decls (programTheta P b) F R [] L = fun π => if π = [] then some L else F π := by
  funext π; simp [famDescUpdate, hR]

/-- Transport a derivation along equations of its three output components. -/
def castOut {DD : Decls} {FD : List FunDecl} {Θ : Theta} {Γ : TEnv} {Sg : LocSet} {C : CEnv}
    {A A₁ A₂ : AEnv} {N U N₁ N₂ U₁ U₂ : LocSet} {e : Expr} {t : LTy}
    (hA : A₁ = A₂) (hN : N₁ = N₂) (hU : U₁ = U₂)
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A₁, N₁, U₁, e, t⟩) :
    HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A₂, N₂, U₂, e, t⟩ := hA ▸ hN ▸ hU ▸ D

/-! ### Freshness helpers -/

theorem notin_tenv_update {a : Atom} {Γ : TEnv} {x : Var} {t : LTy} (h : a ∉ Γ.atoms)
    (ht : t.loc.atom ≠ a) : a ∉ TEnv.atoms (Function.update Γ x (some t)) := by
  rintro ⟨y, t', hy, he⟩
  by_cases hxy : y = x
  · subst hxy; simp at hy; subst hy; exact ht he
  · rw [Function.update_of_ne hxy] at hy; exact h ⟨y, t', hy, he⟩

theorem notin_cenv_update {a : Atom} {C : CEnv} {l : Loc} {le : LocExpr} (h : a ∉ C.atoms)
    (hl : l.atom ≠ a) (hle : a ∉ locAtoms le.locs) : a ∉ CEnv.atoms (Function.update C l (some le)) := by
  rintro ⟨l', le', hl', he⟩
  by_cases h' : l' = l
  · subst h'; simp at hl'; subst hl'
    rcases he with he | he
    · exact hl he
    · exact hle he
  · rw [Function.update_of_ne h'] at hl'; exact h ⟨l', le', hl', he⟩

theorem notin_cenv_empty {a : Atom} : a ∉ CEnv.atoms (fun _ => none) := by
  rintro ⟨l, le, h, -⟩; cases h

theorem notin_tenv_empty {a : Atom} : a ∉ TEnv.atoms (fun _ => none) := by
  rintro ⟨x, t, h, -⟩; cases h

theorem notin_aenv_ins {a : Atom} {A : AEnv} {R : Region} (h : a ∉ A.atoms) :
    a ∉ (A.insertUnstarted R).atoms := by
  rintro ⟨R', F', π, hA, he⟩
  by_cases h' : R' = R
  · subst h'; simp [AEnv.insertUnstarted] at hA
  · simp [AEnv.insertUnstarted, Function.update_of_ne h'] at hA; exact h ⟨R', F', π, hA, he⟩

theorem notin_bootA {a L : Atom} {R : Region} (h : L ≠ a) :
    a ∉ (bootA decls (programTheta P b) R L).atoms := by
  rintro ⟨R', F', π, hA, he⟩
  unfold bootA at hA; split_ifs at hA; cases hA
  unfold constFam at he; split_ifs at he; cases he; exact h rfl

theorem notin_start {Θ : Theta} {a L : Atom} {A : AEnv} {R : Region} (h : a ∉ A.atoms)
    (hL : L ≠ a) : a ∉ (A.start decls Θ R L).atoms := by
  rintro ⟨R', F', π, hA, he⟩
  by_cases h' : R' = R
  · subst h'; simp [AEnv.start] at hA; subst hA
    unfold constFam at he; split_ifs at he; cases he; exact hL rfl
  · simp [AEnv.start, Function.update_of_ne h'] at hA; exact h ⟨R', F', π, hA, he⟩

theorem notin_rootFamily {Θ : Theta} {a L : Atom} {R : Region} (h : L ≠ a) :
    a ∉ LocSet.atoms (rootFamily decls Θ L R) := by
  rintro ⟨l, hl, he⟩; exact h (hl.1 ▸ he)

/-- The position `R0.ε`. -/
def ρ0 : Pos := ⟨rR0, []⟩
/-- The position `R2.ε`. -/
def ρ2 : Pos := ⟨rR2, []⟩
/-- The position `R.ε`. -/
def ρR : Pos := ⟨rR, []⟩

local macro "wsimp" : tactic => `(tactic| simp [Loc.root, rootFamily, bootA, constFam,
  famDescUpdate, AEnv.set, AEnv.start, AEnv.insertUnstarted, AEnv.remove, Function.update_apply,
  InFieldLinks,
  LocExpr.IsAdvField, aL, aL0, aL1, aL2, aL3, aL5, aL6, rR, rR0, rR1, rR2, Loc.mk.injEq,
  Pos.mk.injEq, AObs, Pos.extend, InSources, LocExpr.pred, scheme, fdCopy, LocSet.atoms,
  LocSet.regions, InDom, InDom2, Θ2, ρ0, ρ2, ρR] )

/-! ### T-FunctionDef for `copy` -/

/-- `copy` is well typed: T-FunctionDef, whose body types the recursive call by
T-App through `Function(copy)`, the declaration itself. -/
theorem funOk : Nonempty (FunOk decls [fdCopy] (programTheta P b) fdCopy) := by
  refine ⟨FunOk.tFun fdCopy ∅ {Loc.root aL0 rR0}
    ⟨rfl, rfl, fun i hi _ _ => by simp [fdCopy] at hi; subst hi; rfl, fun _ => rfl⟩
    (by decide) (List.nodup_singleton _)
    (HasType.tCase _ _ _ _ _ _ _ _ _ (.var vx) tNat (Loc.root aL1 rR1) pats ⟨tNat, Loc.root aL0 rR0⟩
      (HasType.tVar _ _ _ _ _ _ vx tNat tNat (Loc.root aL1 rR1) rfl (by wsimp) hΘ1 (.nil _))
      (by decide)
      (fun K' τs' h => by
        rw [inCtors_iff] at h
        rcases h with ⟨-, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
        · exact ⟨_, List.mem_cons_self .., rfl⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl⟩)
      (fun i => match i with
        | ⟨0, _⟩ =>
          PatType.tPat tNat (Loc.root aL1 rR1) _ _ _ _ _ _ _ _ _ kZ [] _ _ [] inC_Z rfl
            (fun i hi => absurd hi (by simp)) (by simp) List.nodup_nil List.nodup_nil (by simp)
            (castOut ?zA ?zN ?zU
              (HasType.tData _ _ _ _ _ _ kZ aL0 ρ0 [] tNat tNat [] (fun _ => aL0) (fun _ => aL0)
                (constFam decls (programTheta P b) rR0 aL0)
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
                (by wsimp)
                (fun j => absurd j.2 (by simp))
                (fun t => absurd t.2 (by simp))))
        | ⟨1, _⟩ =>
          PatType.tPat tNat (Loc.root aL1 rR1) _ _ _ _ _ _ _ _ _ kS [(vy, ⟨tNat, Loc.root aL2 rR1⟩)]
            _ _ [tNat] inC_S rfl
            (fun i hi _ => by simp at hi; subst hi; simp [Loc.root])
            ?sfresh (by simp) (by simp) (by wsimp)
            (castOut ?sA ?sN ?sU
              (HasType.tAdvTags _ _ _ _ _ _ _ _ _ aL3 aL0 aL0 ρ0 kS tNat tNat [tNat]
                (constFam decls (programTheta P b) rR0 aL0) _ _
                (by wsimp) (by wsimp) hΘ0 (.nil _) inC_S (by decide)
                ⟨rfl, by wsimp, 0, fun _ => aL0, rfl, rfl, fun i h1 h2 => absurd h2 (by omega)⟩
                ⟨by omega, rfl, fun _ => aL0, rfl, rfl, fun k h1 h2 => absurd h2 (by simp; omega)⟩
                (fun κ π' h => absurd ((pathOf_iff _).1 h) (by simp))
                ?s3fresh ?s3N'' (by wsimp) (by wsimp)
                (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vz tNat (Loc.root aL3 rR0) _ _ _
                  (HasType.tApp _ _ _ _ _ _ vcopy scheme [vx] body
                    [Loc.root aL2 rR1, Loc.root aL3 rR0] [.var vy] (Loc.root aL3 rR0) tNat
                    ⟨fdCopy, List.mem_singleton_self _, rfl, rfl, rfl, rfl,
                      fun _ h _ => List.mem_singleton.1 h⟩
                    ⟨rfl, rfl, fun i hi _ _ => by simp at hi; subst hi; rfl, fun _ => rfl⟩ rfl
                    ?hcons rfl hΘ0 (.nil _) (by wsimp) (by wsimp) (by wsimp)
                    (fun πc h hne => absurd ((pathOf_iff _).1 h) hne)
                    (fun πc h hne => absurd ((pathOf_iff _).1 h) hne)
                    (fun πc h hne => absurd ((pathOf_iff _).1 h) hne)
                    (fun i => match i with
                      | ⟨0, _⟩ => HasType.tVar _ _ _ _ _ _ vy tNat tNat (Loc.root aL2 rR1)
                          (by simp [TEnv.extend]) (by wsimp) hΘ1 (.nil _)))
                  (HasType.tData _ _ _ _ _ _ kS aL0 ρ0 [.var vz] tNat tNat [tNat] (fun _ => aL0)
                    (fun _ => aL3)
                    (famDescUpdate decls (programTheta P b)
                      (constFam decls (programTheta P b) rR0 aL0) rR0 [] aL3)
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
                    (by wsimp)
                    (fun j => absurd j.2 (by simp))
                    (fun t => match t with
                      | ⟨0, _⟩ => HasType.tVar _ _ _ _ _ _ vz tNat tNat (Loc.root aL3 rR0)
                          (by simp [TEnv.extend]) (by simp) hΘ0 (.nil _))))))
        | ⟨n + 2, h⟩ => absurd h (by simp [pats])))
    (by simp) rfl ⟨_, hΘ0⟩⟩
  case zA =>
    funext R; by_cases h : R = rR0
    · subst h; simp [AEnv.set, bootA, fdu_eq, constFam_eq, ρ0, fdCopy, scheme, Loc.root]
      funext π; by_cases hπ : π = [] <;> simp [hπ]
    · simp [AEnv.set, bootA, h, fdCopy, scheme, Loc.root, ρ0]
  case zN => ext ⟨a, r, p⟩; wsimp
  case zU => ext ⟨a, r, p⟩; wsimp
  case sA =>
    funext R; by_cases h : R = rR0
    · subst h; simp [AEnv.set, bootA, fdu_eq, constFam_eq, ρ0, fdCopy, scheme, Loc.root]
      funext π; by_cases hπ : π = [] <;> simp [hπ]
    · simp [AEnv.set, bootA, h, fdCopy, scheme, Loc.root, ρ0]
  case sN =>
    ext ⟨a, r, p⟩; wsimp
    rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) h4
    · exact ⟨h1, h2, h3⟩
    · exact absurd h3 (h4 h1 h2)
  case sU => ext ⟨a, r, p⟩; wsimp
  case hcons =>
    intro i κ hi hκ _ _ h
    simp [scheme] at hi hκ
    rcases i with _ | _ | i <;> rcases κ with _ | _ | κ <;> simp_all [scheme, rR0, rR1] <;> omega
  case s3N'' => wsimp
  case sfresh =>
    intro b' hb; simp at hb; subst hb
    refine ⟨?_, ?_, notin_cenv_empty, notin_bootA (by decide), notin_rootFamily (by decide), ?_⟩
    · rintro ⟨x, t, h, he⟩
      simp [paramEnv, fdCopy, scheme] at h
      obtain ⟨-, rfl⟩ := h; simp [Loc.root, aL1, aL2] at he
    · wsimp
    · simp [LocSet.atoms]
  case s3fresh =>
    refine ⟨?_, ?_, notin_cenv_empty, notin_bootA (by decide), notin_rootFamily (by decide), ?_⟩
    · refine notin_tenv_update ?_ (by decide)
      rintro ⟨x, t, h, he⟩
      simp [paramEnv, fdCopy, scheme] at h
      obtain ⟨-, rfl⟩ := h; simp [Loc.root, aL1, aL3] at he
    · wsimp
    · simp [LocSet.atoms]

/-! ### The T-Program derivation -/

theorem hprog : ∃ A' N' U', Nonempty
    (ProgType (programTheta P b) P b.R b.L A' N' U' ⟨tNat, Loc.root aL rR⟩) := by
  obtain ⟨fok⟩ := funOk
  refine ⟨_, _, _, ⟨ProgType.tProg _ _ _ _ tNat wfDecl
    (fun i => match i with | ⟨0, _⟩ => fok | ⟨n + 1, h⟩ => absurd h (by simp)) (by simp)
    ⟨by simp [fdCopy, body, pats, bodyS, Expr.locvals, Pat.listLocvals, Pat.locvals, Val.locvals],
      by simp [main, Expr.locvals, Val.locvals]⟩ hΘ
    (HasType.tRegion _ _ _ _ _ _ _ _ _ rR2 tNat _ ⟨tNat, Loc.root aL rR⟩ hΘ2_none ?rfresh
      (HasType.tStart _ _ _ _ _ _ _ _ _ aL5 rR2 tNat _ _ (by wsimp) hΘ2 ?fresh5 ?N5 (by wsimp)
        (HasType.tAdvTags _ _ _ _ _ _ _ _ _ aL6 aL5 aL5 ρ2 kS tNat tNat [tNat]
          (constFam decls Θ2 rR2 aL5) _ _
          (by wsimp) (by wsimp) hΘ2 (.nil _) inC_S (by decide)
          ⟨rfl, by wsimp, 0, fun _ => aL5, rfl, rfl, fun i h1 h2 => absurd h2 (by omega)⟩
          ⟨by omega, rfl, fun _ => aL5, rfl, rfl, fun k h1 h2 => absurd h2 (by simp; omega)⟩
          (fun κ π' h => absurd ((pathOf_iff _).1 h) (by simp))
          ?fresh6 ?N6 (by wsimp) (by wsimp)
          (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vw tNat (Loc.root aL6 rR2) _ _ _
            (HasType.tData _ _ _ _ _ _ kZ aL6 ρ2 [] tNat tNat [] (fun _ => aL6) (fun _ => aL6)
              (famDescUpdate decls Θ2
                (constFam decls Θ2 rR2 aL5) rR2 [] aL6)
              inC_Z hΘ2 (.nil _) rfl rfl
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
            (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vm tNat (Loc.root aL5 rR2) _ _ _
              (HasType.tData _ _ _ _ _ _ kS aL5 ρ2 [.var vw] tNat tNat [tNat] (fun _ => aL5)
                (fun _ => aL6)
                (famDescUpdate decls Θ2
                  (famDescUpdate decls Θ2
                    (constFam decls Θ2 rR2 aL5) rR2 [] aL6) rR2 [] aL6)
                inC_S hΘ2 (.nil _) rfl rfl
                (fun j h1 h2 => absurd h2 (by simp; omega))
                (fun _ => by wsimp)
                (fun k h1 h2 => absurd h2 (by simp; omega))
                (by wsimp) (by wsimp)
                (fun j h1 h2 => absurd h2 (by simp; omega))
                (fun π' h hne => absurd ((pathOf_iff _).1 h) hne)
                ⟨fun _ => by wsimp, fun h => absurd h (by simp)⟩
                (fun j h1 h2 => absurd h2 (by simp; omega))
                (fun t ht => by wsimp)
                (by wsimp)
                (fun j => absurd j.2 (by simp))
                (fun t => match t with
                  | ⟨0, _⟩ => HasType.tVar _ _ _ _ _ _ vw tNat tNat (Loc.root aL6 rR2) (by simp)
                      (by simp) hΘ2 (.nil _)))
              (HasType.tApp _ _ _ _ _ _ vcopy scheme [vx] body
                [Loc.root aL5 rR2, Loc.root aL rR] [.var vm] (Loc.root aL rR) tNat
                ⟨fdCopy, List.mem_singleton_self _, rfl, rfl, rfl, rfl,
                  fun _ h _ => List.mem_singleton.1 h⟩
                ⟨rfl, rfl, fun i hi _ _ => by simp at hi; subst hi; rfl, fun _ => rfl⟩ rfl
                ?hcons rfl hΘ2R (.nil _) (by wsimp) (by wsimp) (by wsimp)
                (fun πc h hne => absurd ((pathOf_iff _).1 h) hne)
                (fun πc h hne => absurd ((pathOf_iff _).1 h) hne)
                (fun πc h hne => absurd ((pathOf_iff _).1 h) hne)
                (fun i => match i with
                  | ⟨0, _⟩ => HasType.tVar _ _ _ _ _ _ vm tNat tNat (Loc.root aL5 rR2)
                      (by simp [vm, vw]) (by simp) hΘ2 (.nil _)))))))
      (by decide) ?hNR ?hUR)
    ?hdisch ?hroot⟩⟩
  case hcons =>
    intro i κ hi hκ _ _ h
    simp [scheme] at hi hκ
    rcases i with _ | _ | i <;> rcases κ with _ | _ | κ <;> simp_all [scheme, rR0, rR1] <;> omega
  case N5 => wsimp
  case N6 => wsimp
  case hdisch => ext ⟨a, r, p⟩; wsimp; intro h1 h2 h3; simp [h1, h2, h3]
  case hroot => wsimp
  case hNR =>
    wsimp
    rintro ⟨a, ⟨r, p⟩⟩ (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) hne1 hne2 <;> simp_all
  case hUR => wsimp
  case rfresh =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨x, t, h, -⟩; cases h
    · simp [LocSet.regions]
    · rintro ⟨l, le, h, he⟩
      simp only [Function.update_apply] at h
      split_ifs at h with h1; cases h; subst h1
      simp [Loc.root, locRegions, LocExpr.locs, LocExpr.bareRegions, rR, rR2] at he
    · simp [AEnv.regionsOcc, bootA, rR, rR2]
    · rintro ⟨l, hl, he⟩; simp [rootFamily] at hl; rw [hl.2.1] at he; exact absurd he (by decide)
    · simp [LocSet.regions]
  case fresh5 =>
    refine ⟨notin_tenv_empty, by simp [LocSet.atoms], ?_, notin_aenv_ins (notin_bootA (by decide)),
      notin_rootFamily (by decide), by simp [LocSet.atoms]⟩
    exact notin_cenv_update notin_cenv_empty (by decide) (by simp [LocExpr.locs, locAtoms])
  case fresh6 =>
    refine ⟨notin_tenv_empty, by simp [LocSet.atoms], ?_,
      notin_start (notin_aenv_ins (notin_bootA (by decide))) (by decide), ?_, by simp [LocSet.atoms]⟩
    · exact notin_cenv_update (notin_cenv_update notin_cenv_empty (by decide)
        (by simp [LocExpr.locs, locAtoms])) (by decide) (by simp [LocExpr.locs, locAtoms])
    · rintro ⟨l, hl | hl, he⟩
      · exact notin_rootFamily (L := aL) (R := rR) (by decide) ⟨l, hl, he⟩
      · exact notin_rootFamily (L := aL5) (R := rR2) (by decide) ⟨l, hl, he⟩

theorem typable : Typable P b := by
  obtain ⟨A', N', U', h⟩ := hprog
  exact ⟨A', N', U', _, h⟩

theorem admitted : Admitted P b := ⟨hcons, hdecl, hsb, typable⟩

/-! ### The run -/

/-- The region D-LetRegion picks fresh for `R2`. -/
def rRf : Region := ⟨4⟩
/-- `Rf.ε`. -/
def ρf : Pos := ⟨rRf, []⟩

/-- Fresh atoms: D-LetLoc-Start and D-LetLoc-Advance-Tags in the main expression. -/
def aF5 : Atom := ⟨10⟩
def aF6 : Atom := ⟨11⟩
/-- Freshen at the first D-App: the clause binder atom and the `letloc` atom. -/
def aY1 : Atom := ⟨12⟩
def aZ1 : Atom := ⟨13⟩
/-- D-Case's fresh binder atom at the first `case`. -/
def aC1 : Atom := ⟨14⟩
/-- D-LetLoc-Advance-Tags's fresh atom in the first call. -/
def aT1 : Atom := ⟨15⟩
/-- Freshen at the second D-App. -/
def aY2 : Atom := ⟨16⟩
def aZ2 : Atom := ⟨17⟩
/-- Freshen's variables at the first and second D-App. -/
def vy1 : Var := ⟨10⟩
def vz1 : Var := ⟨11⟩
def vy2 : Var := ⟨12⟩
def vz2 : Var := ⟨13⟩

/-- `Θ_{P;b}` extended with the fresh region `Rf ↦ Nat`. -/
noncomputable def Θ1 : Theta := Function.update (programTheta P b) rRf (some tNat)

/-- The cursor `⟨1⟩`. -/
def c1 : Cursor := .mk 1 fun _ => none

theorem theta_Rf : programTheta P b rRf = none := by
  cases h : programTheta P b rRf with
  | none => rfl
  | some τ =>
    obtain ⟨hR, -⟩ := theta_iff.1 h
    simp [rRf, rR, rR0, rR1] at hR

@[simp] theorem Θ1_Rf : Θ1 rRf = some tNat := by simp [Θ1]
@[simp] theorem Θ1_R : Θ1 rR = some tNat := by
  rw [Θ1, Function.update_of_ne (by decide)]; exact hΘ

/-- The instantiated clauses of `copy`'s body at a call whose input is at `Rf`
and whose output is at `aout^R`, freshened with `ay, az, y, z`. -/
def patsI (ay az : Atom) (y z : Var) (aout : Atom) : List Pat :=
  [.mk kZ [] (.datacon kZ (Loc.root aout rR) []),
   .mk kS [(y, ⟨tNat, Loc.root ay rRf⟩)]
     (.letloc (Loc.root az rR) (.advTags (Loc.root aout rR) kS)
       (.letE z ⟨tNat, Loc.root az rR⟩ (.app vcopy [Loc.root ay rRf, Loc.root az rR] [.var y])
         (.datacon kS (Loc.root aout rR) [.var z])))]

/-- The main expression's tail after its two `letloc`s, at region `r` and atoms `a5, a6`. -/
def inner (r : Region) (a5 a6 : Atom) : Expr :=
  .letE vw ⟨tNat, Loc.root a6 r⟩ (.datacon kZ (Loc.root a6 r) [])
    (.letE vm ⟨tNat, Loc.root a5 r⟩ (.datacon kS (Loc.root a5 r) [.var vw])
      (.app vcopy [Loc.root a5 r, Loc.root aL rR] [.var vm]))

def e1 : Expr :=
  .letloc (Loc.root aL5 rRf) (.start rRf tNat)
    (.letloc (Loc.root aL6 rRf) (.advTags (Loc.root aL5 rRf) kS) (inner rRf aL5 aL6))
def e2 : Expr := .letloc (Loc.root aL6 rRf) (.advTags (Loc.root aF5 rRf) kS) (inner rRf aF5 aL6)
def e3 : Expr := inner rRf aF5 aF6
def e4 : Expr :=
  .letE vw ⟨tNat, Loc.root aF6 rRf⟩ (.val (.locval (Loc.root aF6 rRf)))
    (.letE vm ⟨tNat, Loc.root aF5 rRf⟩ (.datacon kS (Loc.root aF5 rRf) [.var vw])
      (.app vcopy [Loc.root aF5 rRf, Loc.root aL rR] [.var vm]))
def e5 : Expr :=
  .letE vm ⟨tNat, Loc.root aF5 rRf⟩ (.datacon kS (Loc.root aF5 rRf) [.locval (Loc.root aF6 rRf)])
    (.app vcopy [Loc.root aF5 rRf, Loc.root aL rR] [.var vm])
def e6 : Expr :=
  .letE vm ⟨tNat, Loc.root aF5 rRf⟩ (.val (.locval (Loc.root aF5 rRf)))
    (.app vcopy [Loc.root aF5 rRf, Loc.root aL rR] [.var vm])
def e7 : Expr := .app vcopy [Loc.root aF5 rRf, Loc.root aL rR] [.locval (Loc.root aF5 rRf)]
def e8 : Expr := .case (.locval (Loc.root aF5 rRf)) (patsI aY1 aZ1 vy1 vz1 aL)
def e9 : Expr :=
  .letloc (Loc.root aZ1 rR) (.advTags (Loc.root aL rR) kS)
    (.letE vz1 ⟨tNat, Loc.root aZ1 rR⟩
      (.app vcopy [Loc.root aC1 rRf, Loc.root aZ1 rR] [.locval (Loc.root aC1 rRf)])
      (.datacon kS (Loc.root aL rR) [.var vz1]))
def e10 : Expr :=
  .letE vz1 ⟨tNat, Loc.root aT1 rR⟩
    (.app vcopy [Loc.root aC1 rRf, Loc.root aT1 rR] [.locval (Loc.root aC1 rRf)])
    (.datacon kS (Loc.root aL rR) [.var vz1])
def e11 : Expr :=
  .letE vz1 ⟨tNat, Loc.root aT1 rR⟩ (.case (.locval (Loc.root aC1 rRf)) (patsI aY2 aZ2 vy2 vz2 aT1))
    (.datacon kS (Loc.root aL rR) [.var vz1])
def e12 : Expr :=
  .letE vz1 ⟨tNat, Loc.root aT1 rR⟩ (.datacon kZ (Loc.root aT1 rR) [])
    (.datacon kS (Loc.root aL rR) [.var vz1])
def e13 : Expr :=
  .letE vz1 ⟨tNat, Loc.root aT1 rR⟩ (.val (.locval (Loc.root aT1 rR)))
    (.datacon kS (Loc.root aL rR) [.var vz1])
def e14 : Expr := .datacon kS (Loc.root aL rR) [.locval (Loc.root aT1 rR)]
def eFin : Expr := .val (.locval (Loc.root aL rR))

def M0 : MEnv := initM b c0
def M2 : MEnv := Function.update M0 ⟨aF5, ρf⟩ (some c0)
def M3 : MEnv := Function.update M2 ⟨aF6, ρf⟩ (some c1)
def M9 : MEnv := Function.update M3 ⟨aC1, ρf⟩ (some c1)
def MFin : MEnv := Function.update M9 ⟨aT1, ρR⟩ (some c1)

def S4 : Store := [(⟨ρf, 1⟩, kZ)]
def S6 : Store := [(⟨ρf, 1⟩, kZ), (⟨ρf, 0⟩, kS)]
def S13 : Store := [(⟨ρf, 1⟩, kZ), (⟨ρf, 0⟩, kS), (⟨ρR, 1⟩, kZ)]
def SFin : Store := [(⟨ρf, 1⟩, kZ), (⟨ρf, 0⟩, kS), (⟨ρR, 1⟩, kZ), (⟨ρR, 0⟩, kS)]

theorem step_eq {DD : Decls} {FD : List FunDecl} {Θ Θ' : Theta} {S S' S'' : Store}
    {M M' M'' : MEnv} {e e' e'' : Expr} (h : Step DD FD Θ S M e Θ' S' M' e')
    (hS : S' = S'') (hM : M' = M'') (he : e' = e'') :
    Nonempty (Step DD FD Θ S M e Θ' S'' M'' e'') := by
  subst hS hM he; exact ⟨h⟩

theorem notin_M_update {a : Atom} {M : MEnv} {l : Loc} {c : Cursor} (h : a ∉ M.atoms)
    (hl : l.atom ≠ a) : a ∉ MEnv.atoms (Function.update M l (some c)) := by
  rintro ⟨l', hl', he⟩
  by_cases h' : l' = l
  · subst h'; exact hl he
  · rw [Function.update_of_ne h'] at hl'; exact h ⟨l', hl', he⟩

theorem notin_M0 {a : Atom} (ha : aL ≠ a) : a ∉ M0.atoms := by
  have : a ∉ MEnv.atoms (fun _ => none) := by rintro ⟨l, hl, -⟩; simp at hl
  exact notin_M_update this ha

/-- 1. D-LetRegion: `R2` becomes the fresh `Rf`, and `Θ` gains `Rf ↦ Nat`. -/
theorem step1 : Nonempty (Step P.decls P.funs (programTheta P b) [] M0 P.main Θ1 [] M0 e1) := by
  refine step_eq (Step.ctx .hole _ _ _ main _ _ _ _
    (BStep.letRegion (programTheta P b) [] M0 rR2 tNat _ rRf ⟨by simp [Store.regions], ?_,
      by decide, by decide, theta_Rf⟩ (by open_region))) rfl rfl ?_
  · rintro ⟨l, hl, he⟩
    by_cases h : l = Loc.root aL rR
    · subst h; simp [Loc.root, rR, rRf] at he
    · simp [M0, initM, Function.update_of_ne h] at hl
  · simp [Ctx.fill, RegRen.expr, e1, inner, Expr.mapLocs, RegRen.loc, RegRen.pos, Region.rename,
      Loc.root, LTy.mapLoc, Val.mapLocs, LocExpr.mapLocs, rR, rR2, rRf]

theorem mres {M : MEnv} {a : Atom} {r : Region} {c : Cursor} (hr : Θ1 r = some tNat)
    (hM : M ⟨a, ⟨r, []⟩⟩ = some c) : MRes decls Θ1 M ⟨a, ⟨r, []⟩⟩ c :=
  ⟨[], [], tNat, tNat, c, hM, rfl, hr, .nil _, .nil _, rfl⟩

local macro "msimp" : tactic => `(tactic| simp [M0, M2, M3, M9, MFin, initM, Function.update_apply,
  Loc.root, ρf, ρR, aL, aF5, aF6, aC1, aT1, rR, rRf, Loc.mk.injEq, Pos.mk.injEq])

local macro "esimp" : tactic => `(tactic| simp [Ctx.fill, AtomRen.expr, Expr.mapLocs, AtomRen.loc,
  Loc.mapAtom, Atom.rename, Loc.root, LTy.mapLoc, Val.mapLocs, LocExpr.mapLocs, Expr.subst1,
  Expr.substV, Val.substV, vecSubst, dropVars, rangeVars, Expr.freeVars, Val.vars, renameBinders,
  overlay, inner, e2, e3, e4, e5, e6, e7, aL, aL5, aL6, aF5, aF6, vw, vm])

/-- 2. D-LetLoc-Start: `L5` becomes the fresh `F5`, at the zero cursor. -/
theorem step2 : Nonempty (Step P.decls P.funs Θ1 [] M0 e1 Θ1 [] M2 e2) :=
  step_eq (Step.ctx .hole _ _ _ e1 _ _ _ _
    (BStep.letLocStart Θ1 [] M0 aL5 rRf tNat _ aF5 c0 Θ1_Rf hzero
      ⟨notin_M0 (by decide), by decide, by decide⟩ (by open_atom))) rfl rfl (by esimp)

/-- 3. D-LetLoc-Advance-Tags: `L6` becomes the fresh `F6`, at `tagNext(c₀) = ⟨1⟩`. -/
theorem step3 : Nonempty (Step P.decls P.funs Θ1 [] M2 e2 Θ1 [] M3 e3) :=
  step_eq (Step.ctx .hole _ _ _ e2 _ _ _ _
    (BStep.letLocTags Θ1 [] M2 aL6 aF5 ρf kS _ aF6 c0 (mres Θ1_Rf (by msimp))
      ⟨notin_M_update (notin_M0 (by decide)) (by decide), by decide, by decide⟩ (by open_atom))) rfl rfl
    (by esimp)

/-- 4. D-DataConstructor: `Z` at `F6^Rf`, cell `Rf.ε[1]`. -/
theorem step4 : Nonempty (Step P.decls P.funs Θ1 [] M3 e3 Θ1 S4 M3 e4) :=
  step_eq (Step.ctx (.letC vw ⟨tNat, Loc.root aF6 rRf⟩ .hole _) _ _ _
    (.datacon kZ (Loc.root aF6 rRf) []) _ _ _ _
    (BStep.dataCon Θ1 [] M3 kZ (Loc.root aF6 rRf) [] 1 (fun _ => none) (mres Θ1_Rf (by msimp; rfl))))
    rfl rfl rfl

/-- 5. D-Let-Val for `w`. -/
theorem step5 : Nonempty (Step P.decls P.funs Θ1 S4 M3 e4 Θ1 S4 M3 e5) :=
  step_eq (Step.ctx .hole _ _ _ e4 _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))) rfl rfl (by esimp)

/-- 6. D-DataConstructor: `S` at `F5^Rf`, cell `Rf.ε[0]`. -/
theorem step6 : Nonempty (Step P.decls P.funs Θ1 S4 M3 e5 Θ1 S6 M3 e6) :=
  step_eq (Step.ctx (.letC vm ⟨tNat, Loc.root aF5 rRf⟩ .hole _) _ _ _
    (.datacon kS (Loc.root aF5 rRf) [.locval (Loc.root aF6 rRf)]) _ _ _ _
    (BStep.dataCon Θ1 S4 M3 kS (Loc.root aF5 rRf) _ 0 (fun _ => none) (mres Θ1_Rf (by msimp; rfl))))
    rfl rfl rfl

/-- 7. D-Let-Val for `m`. -/
theorem step7 : Nonempty (Step P.decls P.funs Θ1 S6 M3 e6 Θ1 S6 M3 e7) :=
  step_eq (Step.ctx .hole _ _ _ e6 _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))) rfl rfl (by esimp)

/-- `Freshen(e)` of `copy`'s body, with the clause binder `y`, its atom `L2`,
the `letloc` atom `L3` and the `let` variable `z` renamed to `y', ay, az, z'`. -/
def bodyF (ay az : Atom) (y z : Var) : Expr :=
  .case (.var vx)
    [.mk kZ [] (.datacon kZ (Loc.root aL0 rR0) []),
     .mk kS [(y, ⟨tNat, Loc.root ay rR1⟩)]
       (.letloc (Loc.root az rR0) (.advTags (Loc.root aL0 rR0) kS)
         (.letE z ⟨tNat, Loc.root az rR0⟩ (.app vcopy [Loc.root ay rR1, Loc.root az rR0] [.var y])
           (.datacon kS (Loc.root aL0 rR0) [.var z])))]

theorem freshen_body (ay az : Atom) (y z : Var) :
    freshenE Ren.id ⟨[ay, az], [], [y, z]⟩ body = some (bodyF ay az y z, ⟨[], [], []⟩) := by
  simp [freshenE, freshenPats, body, pats, bodyS, bodyF, Supply.takeBinders, Supply.takeVar,
    Supply.takeAtom, Ren.id, Ren.val, Ren.loc, Ren.lty, Ren.locExpr, LocExpr.mapLocs,
    Loc.root, aL0, aL2, aL3]

theorem hshape1 : scheme.Shaped [Val.locval (Loc.root aF5 rRf)].length :=
  ⟨rfl, rfl, fun i hi _ _ => by simp at hi; subst hi; rfl, fun _ => rfl⟩

theorem hconsLocs (locs : List Loc) (hl : locs.length = 2) :
    ∀ i κ (hi : i < scheme.quant.length) (hκ : κ < scheme.quant.length)
      (hi' : i < locs.length) (hκ' : κ < locs.length),
      scheme.quant[i].2 = scheme.quant[κ].2 → locs[i].pos = locs[κ].pos := by
  intro i κ hi hκ _ _ h
  simp [scheme] at hi hκ
  rcases i with _ | _ | i <;> rcases κ with _ | _ | κ <;> simp_all [scheme, rR0, rR1] <;> omega

theorem hfunCopy : FunctionLookup P.funs vcopy scheme [vx] body :=
  ⟨fdCopy, List.mem_singleton_self _, rfl, rfl, rfl, rfl, fun _ h _ => List.mem_singleton.1 h⟩

local macro "lsimp" : tactic => `(tactic| simp [Ctx.fill, LocSubst.expr, Expr.mapLocs,
  Pat.listMapLocs, Pat.mapLocs, LocSubst.loc, LocSubst.targetPos, LocSubst.pairs, LocSubst.atomMap,
  Pos.extend, scheme, Expr.substVec, Expr.substV, Pat.listSubstV, Pat.substV, Val.substV, vecSubst,
  dropVars, rangeVars, Expr.freeVars, Pat.listFreeVars, Pat.freeVars, Val.vars, renameBinders,
  overlay, Loc.root, LTy.mapLoc, Val.mapLocs, LocExpr.mapLocs, bodyF, patsI, e8, e11, rR, rR0, rR1,
  rRf, aL0, aL1, aL, aF5, aC1, aT1, vx, vy1, vz1, vy2, vz2, aY1, aZ1, aY2, aZ2])

/-- 8. D-App: the call `copy [F5^Rf, L^R] [locval(F5^Rf)]`; Freshen renames the
body's binders `y, L2, L3, z` to `y1, Y1, Z1, z1`, and `σ` sends `L1^R1 ↦ F5^Rf`,
`L0^R0 ↦ L^R`. -/
theorem step8 : Nonempty (Step P.decls P.funs Θ1 S6 M3 e7 Θ1 S6 M3 e8) :=
  step_eq (Step.ctx .hole _ _ _ e7 _ _ _ _
    (BStep.app Θ1 S6 M3 vcopy [Loc.root aF5 rRf, Loc.root aL rR] [.locval (Loc.root aF5 rRf)]
      scheme [vx] body _ _ _ hfunCopy hshape1 rfl rfl (hconsLocs _ rfl)
      ⟨by decide, List.nodup_nil, by decide,
        by
          intro a ha; simp at ha
          rcases ha with rfl | rfl <;>
            exact ⟨notin_M_update (notin_M_update (notin_M0 (by decide)) (by decide)) (by decide),
              by decide, by decide⟩,
        by simp,
        by intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact ⟨by decide, by decide⟩⟩
      (freshen_body aY1 aZ1 vy1 vz1) (by decide) (by decide) (by decide)))
    rfl rfl (by lsimp)

theorem isCursor (n : ℕ) : IsCursor decls tNat (.mk n fun _ => none) :=
  .mk _ _ _ (fun _ => tNat) (fun κ => by simpa using not_inFac κ) (by simp) (by simp)

/-- The traversal of a `Z` written at cell `ρ[1]`: from `⟨1⟩` to `⟨2⟩`. -/
def vwfZ (S : Store) (ρ : Pos) (hread : Holds S ρ 1 kZ) :
    VWF decls S ρ c1 tNat (.mk 2 fun _ => none) :=
  VWF.data ρ 1 (fun _ => none) tNat kZ [] 0 0 (fun _ => c1)
    (fun j => j.elim0) (fun j => j.elim0) (fun _ => .mk 2 fun _ => none) (isCursor 1) hread inC_Z
    rfl rfl rfl (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) rfl (fun k => k.elim0)

theorem huniqI (ay az : Atom) (y z : Var) (aout : Atom) :
    ∀ (K : Con) (κ κ' : ℕ) bs bs' e e', (patsI ay az y z aout)[κ]? = some (.mk K bs e) →
      (patsI ay az y z aout)[κ']? = some (.mk K bs' e') → κ' = κ := by
  intro K κ κ' bs bs' e e' h h'
  rcases κ with _ | _ | κ <;> rcases κ' with _ | _ | κ' <;>
    simp [patsI, kZ, kS] at h h' <;> first | rfl | skip
  all_goals (obtain ⟨rfl, -, -⟩ := h; obtain ⟨h', -, -⟩ := h'; exact absurd h' (by decide))

local macro "csimp" : tactic => `(tactic| simp [Ctx.fill, Expr.mapLocs, Pat.listMapLocs, Pat.mapLocs,
  Loc.mapAtom, Atom.renameVec, Expr.substVec, Expr.substV, Pat.listSubstV, Pat.substV, Val.substV,
  vecSubst, dropVars, rangeVars, Expr.freeVars, Pat.listFreeVars, Pat.freeVars, Val.vars,
  renameBinders, overlay, Loc.root, LTy.mapLoc, Val.mapLocs, LocExpr.mapLocs, casePos, patsI, e9,
  e12, rR, rRf, aL, aC1, aT1, aY1, aZ1, aY2, aZ2, vy1, vz1, vy2, vz2, MEnv.extendList, M9, ρf,
  Pos.child, c1])

/-- 9. D-Case on `locval(F5^Rf)`: the tag at `Rf.ε[0]` is `S`; the self-recursive
field's traversal reads the `Z` at `Rf.ε[1]` (VWF from `⟨1⟩` to `⟨2⟩`) and the
binder's fresh atom `C1` is bound at `Rf.ε` to `⟨1⟩`. -/
theorem step9 : Nonempty (Step P.decls P.funs Θ1 S6 M3 e8 Θ1 S6 M9 e9) :=
  step_eq (Step.ctx .hole _ _ _ e8 _ _ _ _
    (BStep.case (hwo := by decide) (hpos := by case_pos) Θ1 S6 M3 (Loc.root aF5 rRf) (patsI aY1 aZ1 vy1 vz1 aL) 0 (fun _ => none) kS tNat
      [tNat] 1 [(vy1, ⟨tNat, Loc.root aY1 rRf⟩)] _ 0 1 (fun _ => c0) (fun j => j.elim0)
      (fun j => j.elim0) (fun k => .mk (k.1 + 1) fun _ => none) [aC1]
      (mres Θ1_Rf (by msimp; rfl)) ⟨1, rfl⟩ inC_S rfl
      (fun κ' bs' e' h => huniqI _ _ _ _ _ kS 1 κ' _ _ _ _ rfl h) rfl
      (fun h hh _ => by simp at hh; subst hh; rfl)
      nf_S.symm rfl rfl (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) rfl
      (fun k => match k with | ⟨0, _⟩ => vwfZ S6 ρf ⟨0, rfl⟩)
      rfl (List.nodup_singleton _)
      (fun a ha => by
        simp at ha; subst ha
        exact ⟨notin_M_update (notin_M_update (notin_M0 (by decide)) (by decide)) (by decide),
          by decide, by decide⟩) (by decide) (by decide) (by decide) (by decide) (by open_case)))
    rfl (by csimp) (by csimp)

/-- 10. D-LetLoc-Advance-Tags: `Z1` becomes the fresh `T1`, at `tagNext(M(L^R)) = ⟨1⟩`. -/
theorem step10 : Nonempty (Step P.decls P.funs Θ1 S6 M9 e9 Θ1 S6 MFin e10) :=
  step_eq (Step.ctx .hole _ _ _ e9 _ _ _ _
    (BStep.letLocTags Θ1 S6 M9 aZ1 aL ρR kS _ aT1 c0 (mres Θ1_R (by msimp))
      ⟨notin_M_update (notin_M_update (notin_M_update (notin_M0 (by decide)) (by decide))
        (by decide)) (by decide), by decide, by decide⟩ (by open_atom))) rfl rfl
    (by simp [Ctx.fill, AtomRen.expr, Expr.mapLocs, AtomRen.loc, Loc.mapAtom, Atom.rename,
      Loc.root, LTy.mapLoc, Val.mapLocs, e10, aZ1, aT1, aC1, aL])

/-- 11. D-App: the recursive call `copy [C1^Rf, T1^R] [locval(C1^Rf)]`, under
`let z1`; Freshen picks `y2, Y2, Z2, z2`, and `σ` sends `L1^R1 ↦ C1^Rf`,
`L0^R0 ↦ T1^R`. -/
theorem step11 : Nonempty (Step P.decls P.funs Θ1 S6 MFin e10 Θ1 S6 MFin e11) :=
  step_eq (Step.ctx (.letC vz1 ⟨tNat, Loc.root aT1 rR⟩ .hole
      (.datacon kS (Loc.root aL rR) [.var vz1])) _ _ _
    (.app vcopy [Loc.root aC1 rRf, Loc.root aT1 rR] [.locval (Loc.root aC1 rRf)]) _ _ _ _
    (BStep.app Θ1 S6 MFin vcopy [Loc.root aC1 rRf, Loc.root aT1 rR] [.locval (Loc.root aC1 rRf)]
      scheme [vx] body _ _ _ hfunCopy hshape1 rfl rfl (hconsLocs _ rfl)
      ⟨by decide, List.nodup_nil, by decide,
        by
          intro a ha; simp at ha
          rcases ha with rfl | rfl <;>
            exact ⟨notin_M_update (notin_M_update (notin_M_update (notin_M_update
              (notin_M0 (by decide)) (by decide)) (by decide)) (by decide)) (by decide),
              by decide, by decide⟩,
        by simp,
        by intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact ⟨by decide, by decide⟩⟩
      (freshen_body aY2 aZ2 vy2 vz2) (by decide) (by decide) (by decide)))
    rfl rfl (by lsimp)

/-- 12. D-Case on `locval(C1^Rf)`: the tag at `Rf.ε[1]` is `Z`; no binders. -/
theorem step12 : Nonempty (Step P.decls P.funs Θ1 S6 MFin e11 Θ1 S6 MFin e12) :=
  step_eq (Step.ctx (.letC vz1 ⟨tNat, Loc.root aT1 rR⟩ .hole
      (.datacon kS (Loc.root aL rR) [.var vz1])) _ _ _
    (.case (.locval (Loc.root aC1 rRf)) (patsI aY2 aZ2 vy2 vz2 aT1)) _ _ _ _
    (BStep.case (hwo := by decide) (hpos := by case_pos) Θ1 S6 MFin (Loc.root aC1 rRf) (patsI aY2 aZ2 vy2 vz2 aT1) 1 (fun _ => none) kZ
      tNat [] 0 [] _ 0 0 (fun _ => c1) (fun j => j.elim0) (fun j => j.elim0)
      (fun _ => .mk 2 fun _ => none) []
      (mres Θ1_Rf (by msimp; rfl)) ⟨0, rfl⟩ inC_Z rfl
      (fun κ' bs' e' h => huniqI _ _ _ _ _ kZ 0 κ' _ _ _ _ rfl h) rfl
      (fun h hh _ => absurd hh (by simp))
      nf_Z.symm rfl rfl (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) rfl
      (fun k => k.elim0) rfl List.nodup_nil (fun a ha => absurd ha (by simp)) (by decide) (by decide) (by decide) (by decide) (by open_case)))
    rfl (by csimp) (by csimp)

/-- 13. D-DataConstructor: `Z` at `T1^R`, cell `R.ε[1]`. -/
theorem step13 : Nonempty (Step P.decls P.funs Θ1 S6 MFin e12 Θ1 S13 MFin e13) :=
  step_eq (Step.ctx (.letC vz1 ⟨tNat, Loc.root aT1 rR⟩ .hole _) _ _ _
    (.datacon kZ (Loc.root aT1 rR) []) _ _ _ _
    (BStep.dataCon Θ1 S6 MFin kZ (Loc.root aT1 rR) [] 1 (fun _ => none) (mres Θ1_R (by msimp; rfl))))
    rfl rfl rfl

/-- 14. D-Let-Val for `z1`. -/
theorem step14 : Nonempty (Step P.decls P.funs Θ1 S13 MFin e13 Θ1 S13 MFin e14) :=
  step_eq (Step.ctx .hole _ _ _ e13 _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))) rfl rfl
    (by simp [Ctx.fill, Expr.subst1, Expr.substV, Val.substV, vecSubst, e14])

/-- 15. D-DataConstructor: `S` at `L^R`, cell `R.ε[0]`. -/
theorem step15 : Nonempty (Step P.decls P.funs Θ1 S13 MFin e14 Θ1 SFin MFin eFin) :=
  step_eq (Step.ctx .hole _ _ _ e14 _ _ _ _
    (BStep.dataCon Θ1 S13 MFin kS (Loc.root aL rR) _ 0 (fun _ => none) (mres Θ1_R (by msimp; rfl))))
    rfl rfl rfl

/-! ### The whole run: fifteen steps to `locval(L^R)` -/

theorem ms_cons {DD : Decls} {FD : List FunDecl} {Θ Θ₁ Θ₂ : Theta} {S S₁ S₂ : Store}
    {M M₁ M₂ : MEnv} {e e₁ e₂ : Expr} (h : Nonempty (Step DD FD Θ S M e Θ₁ S₁ M₁ e₁))
    (r : MultiStep DD FD Θ₁ S₁ M₁ e₁ Θ₂ S₂ M₂ e₂) : MultiStep DD FD Θ S M e Θ₂ S₂ M₂ e₂ := by
  obtain ⟨h⟩ := h; exact .step _ _ _ _ _ _ _ _ _ _ _ _ h r

/-- The finite trace from the initial configuration `⟨Θ_{P;b}; ε; {L^R ↦ c₀}; e₀⟩` to the
value `locval(L^R)`: two D-App steps (the call from `main` and the recursive
call), two D-Case steps, and the construction of `S Z` in `Rf` and its copy in
`R`. Only this trace is proved; termination of `copy` in general is not
claimed. -/
theorem run : MultiStep P.decls P.funs (programTheta P b) [] (initM b c0) P.main
    Θ1 SFin MFin eFin :=
  ms_cons step1 <| ms_cons step2 <| ms_cons step3 <| ms_cons step4 <| ms_cons step5 <|
  ms_cons step6 <| ms_cons step7 <| ms_cons step8 <| ms_cons step9 <| ms_cons step10 <|
  ms_cons step11 <| ms_cons step12 <| ms_cons step13 <| ms_cons step14 <| ms_cons step15 <|
  .refl _ _ _ _

/-- The final store: the input `S Z` in the fresh region `Rf` (written by the
main expression), then its copy `S Z` in `R` (the inner `Z` by the recursive
call, the outer `S` by the outer call). -/
theorem final_store :
    SFin = [(⟨⟨rRf, []⟩, 1⟩, kZ), (⟨⟨rRf, []⟩, 0⟩, kS), (⟨⟨rR, []⟩, 1⟩, kZ), (⟨⟨rR, []⟩, 0⟩, kS)] :=
  rfl

/-- The final location map: `L^R ↦ c₀`, and the fresh `F5^Rf ↦ c₀`, `F6^Rf ↦ ⟨1⟩`,
`C1^Rf ↦ ⟨1⟩`, `T1^R ↦ ⟨1⟩`. -/
theorem final_M : MFin = Function.update (Function.update (Function.update (Function.update
    (Function.update (fun _ => none) (Loc.root aL rR) (some c0)) (Loc.root aF5 rRf) (some c0))
    (Loc.root aF6 rRf) (some c1)) (Loc.root aC1 rRf) (some c1)) (Loc.root aT1 rR) (some c1) := rfl

/-- The traversal of `S Z` from the zero cursor at `ρ`: `S` at `ρ[0]`, then its
self-recursive field, the `Z` at `ρ[1]`; it ends at `⟨2⟩`. -/
def vwfSZ (S : Store) (ρ : Pos) (h0 : Holds S ρ 0 kS) (h1 : Holds S ρ 1 kZ) :
    VWF decls S ρ c0 tNat (.mk 2 fun _ => none) :=
  VWF.data ρ 0 (fun _ => none) tNat kS [tNat] 0 1 (fun _ => c0) (fun j => j.elim0)
    (fun j => j.elim0) (fun k => .mk (k.1 + 1) fun _ => none) (isCursor 0) h0 inC_S rfl rfl rfl
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) rfl
    (fun k => match k with | ⟨0, _⟩ => vwfZ S ρ h1)

/-- The result: the traversal of `Nat` from the zero cursor at `R.ε` over the
final store. -/
def vwfResult : VWF decls SFin ρR c0 tNat (.mk 2 fun _ => none) := vwfSZ SFin ρR ⟨3, rfl⟩ ⟨2, rfl⟩

theorem result_reads : Nonempty (VWF decls SFin ρR c0 tNat (.mk 2 fun _ => none)) := ⟨vwfResult⟩

/-- The result traversal reads exactly `R.ε[0]` and `R.ε[1]`, which hold `S` and
`Z`: the copy in `R` reads back as `S(Z)`. -/
theorem result_tags : vwfResult.reads = {⟨ρR, 0⟩, ⟨ρR, 1⟩} ∧ Holds SFin ρR 0 kS ∧
    Holds SFin ρR 1 kZ := by
  refine ⟨?_, ⟨3, rfl⟩, ⟨2, rfl⟩⟩
  ext a
  simp [vwfResult, vwfSZ, vwfZ, VWF.reads, c0, c1]

/-- The input in `Rf` is untouched and still reads as `S(Z)`. -/
theorem input_reads : Nonempty (VWF decls SFin ρf c0 tNat (.mk 2 fun _ => none)) :=
  ⟨vwfSZ SFin ρf ⟨1, rfl⟩ ⟨0, rfl⟩⟩

/-! ### Type safety, instantiated -/

theorem safe_initial : CfgWF P.decls P.funs (programTheta P b) b [] (initM b c0) P.main tNat := by
  obtain ⟨A', N', U', ⟨Dp⟩⟩ := hprog
  exact (thm_type_safety hcons hdecl hsb Dp hzero (.refl _ _ _ _)).2.1

theorem safe_final : Theta.Ext (programTheta P b) Θ1 ∧
    CfgWF P.decls P.funs Θ1 b SFin MFin eFin tNat ∧ eFin.IsVal := by
  obtain ⟨A', N', U', ⟨Dp⟩⟩ := hprog
  have h := thm_type_safety hcons hdecl hsb Dp hzero run
  exact ⟨h.1, h.2.1, trivial⟩

/-! ### The catalog's claims

Each theorem below states one claim of `mechanization/examples/programs/L12.claims.json` in the
shape `SoCal.Examples.Claim` gives its kind; `SoCal.Examples.Programs.Claims` (generated) checks it
against the claims file. Admission is `admitted` itself. -/

section claims

open SoCal.Exec

/-- Claim `L12.execution`: the run `run` reaches `locval(L^R)`; its final store `SFin`
(`final_store`) has these events at `R`, in write order (the input's are in `Rf`), and reads `S(Z)`
at `R` (`vwfResult`, `result_reads`): one final configuration. The steps are not counted here. -/
theorem claim_execution : Claim.Exec P b [(⟨⟨rR, []⟩, 1⟩, kZ), (⟨⟨rR, []⟩, 0⟩, kS)] (.node kS [.node kZ []]) :=
  ⟨c0, hzero, _, _, _, run, rfl, _, vwfResult, rfl⟩

/-- Claim `L12.type-safety`: `thm_type_safety` from the initial configuration (`safe_initial`
and `safe_final` are its instances at the first and last configurations of `run`). -/
theorem claim_type_safety : Claim.TypeSafety P b := Claim.TypeSafety.of_admitted admitted hzero

end claims

end SoCal.Examples.Legal.L12
