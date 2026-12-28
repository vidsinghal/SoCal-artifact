/-
I28 (illegal: `¬ ConsistentAnnotations` only; typable): a function scheme that
quantifies two locations in one region at two different types.

Purpose. `f`'s scheme quantifies `L1` and `L2` both in region `R1`, and types
the argument at `L1^R1` as `U` and the one at `L2^R1` as `Nat`. A region has
one type (`Θ(R1) = τ_{R1}`): the program region relation `B(P; b)` relates
`R1` both to `U` and to `Nat` (a scheme's argument region at that argument's
type), so it is not single-valued and `ConsistentAnnotations` fails. The rest of
the program is fine:
- def:singlybound permits it: a declaration's bound regions are its scheme's
  quantified regions deduplicated, so `R1` counts once (`hsb`);
- the annotations are declared (`hdecl`);
- and it is typable (`typable`): `Θ_{P;b}` reads `B(P; b)` by choice, so
  `Θ_{P;b}(R1)` is one of `U`, `Nat` (which one is not determined), and
  T-FunctionDef never consults it here, because the body `MkU L0^R0 []` does not
  read its parameters; `f` is never called.
So the rejection is attributable to `ConsistentAnnotations` alone
(`only_consistent`). This is exactly the case consistency exists for: typing is
checked against the single `Θ_{P;b}`, which silently picks one of the two
types. A call of `f` would have to pass a `U` and a `Nat` at one position
(T-App's `hcons`: quantified locations sharing a region are instantiated at
one position), which no `Θ` can type both ways (not proved here: `f` is not
called). The hypothesis is not idle:
without it the conclusion of `thm_type_safety` fails at the zero-step run, since
the initial configuration is not `CfgWF` at `Θ_{P;b}` for any `τ`
(`initial_not_wf`: adequacy's scheme root agreement asks `Θ(R1) = U` and
`Θ(R1) = Nat`).

Listing: generated from `mechanization/examples/programs/I28.program.json` on
`mechanization/examples/illegal/I28-SchemeRegionTwoTypes.md` (types `U` = `tU`, `Nat` = `tNat`;
constructors `MkU` = `kMkU`, `Z` = `kZ`, `S` = `kS`; function `f` = `vf`; variables `x` = `vx`, `y` =
`vy`; atoms `L` = `aL`, `L0` = `aL0`, `L1` = `aL1`, `L2` = `aL2`; regions `R` = `rR`, `R0` = `rR0`,
`R1` = `rR1`). The program data (`decls`, `scheme`, `fd`, `main`, `P`, `b` and the symbols) is
generated into `SoCal.Examples.Programs.I28`.

Classification: illegal, `¬ ConsistentAnnotations P b`
(def:program-region-typing-environment: `B(P; b)` single-valued), with
`SinglyBound`, `DeclaredAnnotations` and `Typable P b` all proved;
`∀ c₀ τ, ¬ CfgWF` at the initial configuration at `Θ_{P;b}`.
-/
import SoCal.Examples.Common
import SoCal.Examples.ClaimShapes
import SoCal.Examples.Programs.I28

namespace SoCal.Examples.Illegal.I28

open SoCal SoCal.Examples

def ρ0 : Pos := ⟨rR, []⟩

@[simp] theorem P_decls : P.decls = decls := rfl
@[simp] theorem P_funs : P.funs = [fd] := rfl
@[simp] theorem P_main : P.main = main := rfl
@[simp] theorem b_R : b.R = rR := rfl
@[simp] theorem b_L : b.L = aL := rfl
@[simp] theorem b_τ : b.τ = tU := rfl

/-! ### The rejection -/

theorem brel_iff {R : Region} {τ : Ty} :
    BRel P b R τ ↔ (R = rR0 ∧ τ = tU) ∨ (R = rR1 ∧ τ = tU) ∨ (R = rR1 ∧ τ = tNat) ∨
      (R = rR ∧ τ = tU) := by
  simp [BRel, P, main, fd, scheme, b, Expr.letregions, Loc.root, eq_comm]
  tauto

theorem rejected : ¬ ConsistentAnnotations P b := fun h =>
  absurd (h rR1 tU tNat (brel_iff.2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    (brel_iff.2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) (by decide)

/-! ### The other three conditions of `Admitted` -/

theorem hdecl : DeclaredAnnotations P b := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [P, main, fd, Expr.letregions]
  · simp [P, main, fd, Expr.starts]
  · simp [P, fd, scheme, decls]
  · exact ⟨_, List.mem_cons_self .., rfl⟩

theorem hsb : SinglyBound P.main P.funs b.L b.R := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro ab hab; simp [P, main, Expr.atomBinders] at hab
  · intro rb hrb; simp [P, main, Expr.regionBinders] at hrb
  · intro i hi
    simp at hi; subst hi
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha
      simp [FunDecl.boundAtoms, fd, scheme, Expr.atomBinders] at ha
      refine ⟨?_, fun j hj hne => absurd (by simpa using hj) hne⟩
      rcases ha with rfl | rfl | rfl <;> decide
    · intro r hr
      simp [FunDecl.boundRegions, fd, scheme, Expr.regionBinders] at hr
      refine ⟨?_, fun j hj hne => absurd (by simpa using hj) hne⟩
      rcases hr with rfl | rfl <;> decide
    · intro ab hab; simp [fd, Expr.atomBinders] at hab
    · intro rb hrb; simp [fd, Expr.regionBinders] at hrb

/-! ### Datatype facts -/

theorem inCtors_iff (τ : Ty) (K : Con) (τs : List Ty) :
    InCtors decls τ K τs ↔ (τ = tU ∧ K = kMkU ∧ τs = []) ∨
      (τ = tNat ∧ ((K = kZ ∧ τs = []) ∨ (K = kS ∧ τs = [tNat]))) := by
  constructor
  · rintro ⟨d, hd, rfl, hK⟩
    simp only [decls, List.mem_cons, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl
    · simp at hK; obtain ⟨rfl, rfl⟩ := hK; simp
    · simp at hK; rcases hK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact ⟨_, List.mem_cons_self .., rfl, by simp⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl, by simp⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl, by simp⟩

/-- Neither datatype has a factored field. -/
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

theorem typeAt_iff {τ : Ty} {π : Path} {τ' : Ty} : TypeAt decls τ π τ' ↔ π = [] ∧ τ' = τ := by
  constructor
  · rintro (_ | ⟨_, _, _, _, _, h, _, _⟩)
    · exact ⟨rfl, rfl⟩
    · exact absurd h (not_inFac _ _)
  · rintro ⟨rfl, rfl⟩; exact .nil _

theorem pathOf_U (π : Path) : PathOf decls tU π ↔ π = [] := pathOf_iff _ _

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
      · simp at hτ'; subst hτ'; exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl⟩
  ordered := by
    intro d hd K τs hK
    simp [decls] at hd
    refine ⟨0, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
    rcases hd with rfl | rfl
    · simp at hK; obtain ⟨-, rfl⟩ := hK; intro j _ h; simp at h
    · simp at hK
      rcases hK with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · intro j _ h; simp at h
      · intro j _ h; simp at h; subst h; rfl
  acyclic := by
    intro τ h
    have : ∀ a c, Packs decls a c → False := by
      rintro a c ⟨K, τs, hK, hc, hne⟩
      rw [inCtors_iff] at hK
      rcases hK with ⟨rfl, -, rfl⟩ | ⟨rfl, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
      · simp at hc
      · simp at hc
      · exact hne (List.mem_singleton.1 hc)
    cases h with
    | single h => exact this _ _ h
    | tail _ h => exact this _ _ h
  inhabited := by
    intro d hd; simp [decls] at hd; rcases hd with rfl | rfl <;> simp

theorem inC_MkU : InCtors decls tU kMkU [] := (inCtors_iff _ _ _).2 (Or.inl ⟨rfl, rfl, rfl⟩)

@[simp] theorem nf_MkU : numFactored [] tU = 0 := rfl

/-! ### `Θ_{P;b}` at the regions the derivation reads

`Θ_{P;b}(R1)` is one of `U`, `Nat`, by choice; it is never read below. -/

theorem theta_of_unique {R : Region} {τ : Ty} (h : BRel P b R τ)
    (hu : ∀ τ', BRel P b R τ' → τ' = τ) : programTheta P b R = some τ := by
  have hex : ∃ τ, BRel P b R τ := ⟨τ, h⟩
  simp only [programTheta, hex, ↓reduceDIte, Option.some.injEq]
  exact hu _ (Classical.choose_spec hex)

theorem hΘ : programTheta P b rR = some tU :=
  theta_of_unique (brel_iff.2 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) fun τ' h => by
    rcases brel_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ <;>
      first | exact absurd h (by decide) | exact h

theorem hΘ0 : programTheta P b rR0 = some tU :=
  theta_of_unique (brel_iff.2 (Or.inl ⟨rfl, rfl⟩)) fun τ' h => by
    rcases brel_iff.1 h with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
      first | exact absurd h (by decide) | exact h

/-- The regions `Θ_{P;b}` is defined at: `R`, `R1`, `R0` (at `R1` with a
type chosen from `U`, `Nat`). -/
theorem theta_isSome_iff {R : Region} : (∃ τ, programTheta P b R = some τ) ↔
    R = rR0 ∨ R = rR1 ∨ R = rR := by
  constructor
  · rintro ⟨τ, h⟩
    rcases brel_iff.1 (brel_of_programTheta h) with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  · intro h
    have hex : ∃ τ, BRel P b R τ := by
      rcases h with rfl | rfl | rfl
      · exact ⟨_, brel_iff.2 (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨_, brel_iff.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      · exact ⟨_, brel_iff.2 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩
    exact ⟨Classical.choose hex, by simp only [programTheta, hex, ↓reduceDIte]⟩

theorem regPath_iff {R : Region} {π : Path} :
    RegPath decls (programTheta P b) R π ↔ (R = rR0 ∨ R = rR1 ∨ R = rR) ∧ π = [] := by
  rw [← theta_isSome_iff]
  simp only [RegPath, pathOf_iff]
  constructor
  · rintro ⟨τ, h, rfl⟩; exact ⟨⟨τ, h⟩, rfl⟩
  · rintro ⟨⟨τ, h⟩, rfl⟩; exact ⟨τ, h, rfl⟩

theorem inDesc_iff {R : Region} {π π' : Path} :
    InDesc decls (programTheta P b) R π π' ↔ (R = rR0 ∨ R = rR1 ∨ R = rR) ∧ π = [] ∧ π' = [] := by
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

/-! ### The T-Program derivation -/

/-- `bootA` after the body's constructor write is `bootA` again. -/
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
    simp [famDescUpdate, constFam]
  · simp [AEnv.set, bootA, h]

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
  ⟨_, _, HasType.tData _ _ _ _ _ _ kMkU aL0 ⟨rR0, []⟩ [] tU tU [] (fun _ => aL0) (fun _ => aL0)
    (constFam decls (programTheta P b) rR0 aL0)
    inC_MkU hΘ0 (.nil _) rfl rfl
    (fun j h1 h2 => absurd h2 (by simp; omega))
    (fun h => absurd h (by simp))
    (fun k h1 h2 => absurd h2 (by simp; omega))
    (by wsimp) (by simp [InFieldLinks])
    (fun j h1 h2 => absurd h2 (by simp; omega))
    (fun π' h hne => absurd ((pathOf_U _).1 h) hne)
    ⟨fun h => absurd h (by simp), fun _ => ⟨by wsimp, by wsimp⟩⟩
    (fun j h1 h2 => absurd h2 (by simp; omega))
    (fun t ht => absurd ht (by simp))
    (by wsimp)
    (fun j => absurd j.2 (by simp))
    (fun t => absurd t.2 (by simp))⟩

/-- Transport a derivation along an equation of its output allocation environment. -/
def castA' {DD : Decls} {FD : List FunDecl} {Θ : Theta} {Γ : TEnv} {Sg : LocSet} {C : CEnv}
    {A A₁ A₂ : AEnv} {N U N' U' : LocSet} {e : Expr} {t : LTy} (h : A₁ = A₂)
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A₁, N', U', e, t⟩) :
    HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A₂, N', U', e, t⟩ := h ▸ D

/-- T-FunctionDef for `f`: the scheme has the rule's shape, its quantified
atoms and parameters are distinct, and the body is typed. -/
noncomputable def funOk : FunOk P.decls P.funs (programTheta P b) fd :=
  FunOk.tFun fd bodyDeriv.1 bodyDeriv.2.1
    ⟨rfl, rfl, fun i hi _ _ => by
      rcases i with _ | _ | i
      · rfl
      · rfl
      · exact absurd hi (by show ¬ (i + 1 + 1 < 2); omega), fun _ => rfl⟩
    (by decide) (by decide)
    (castA' bootA_fdu bodyDeriv.2.2)
    (by ext ⟨a, r, p⟩; simp [bodyDeriv, rootFamily, fd, scheme, Loc.root])
    (by ext ⟨a, r, p⟩; simp [bodyDeriv, fd, scheme, Loc.root])
    ⟨_, by first | exact hΘ0 | exact hΘ | exact hΘ1 | exact hΘ3 | exact hΘ3'⟩

theorem hprog : ∃ A' N' U', Nonempty
    (ProgType (programTheta P b) P b.R b.L A' N' U' ⟨tU, Loc.root aL rR⟩) := by
  refine ⟨_, _, _, ⟨ProgType.tProg _ _ _ _ tU wfDecl
    (fun i => match i with | ⟨0, _⟩ => funOk | ⟨n + 1, h⟩ => absurd h (by simp)) (by simp)
    ⟨by simp [fd, Expr.locvals], by simp [main, Expr.locvals]⟩ hΘ
    (HasType.tData _ _ _ _ _ _ kMkU aL ρ0 [] tU tU [] (fun _ => aL) (fun _ => aL)
      (constFam P.decls (programTheta P b) rR aL)
      inC_MkU hΘ (.nil _) rfl rfl
      (fun j h1 h2 => absurd h2 (by simp; omega))
      (fun h => absurd h (by simp))
      (fun k h1 h2 => absurd h2 (by simp; omega))
      (by wsimp) (by wsimp)
      (fun j h1 h2 => absurd h2 (by simp; omega))
      (fun π' h hne => absurd ((pathOf_U _).1 h) hne)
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

/-- The rejection is attributable to `ConsistentAnnotations` alone. -/
theorem only_consistent :
    DeclaredAnnotations P b ∧ SinglyBound P.main P.funs b.L b.R ∧ Typable P b ∧
      ¬ ConsistentAnnotations P b ∧ ¬ Admitted P b :=
  ⟨hdecl, hsb, typable, rejected, fun h => rejected h.1⟩

/-- Without `ConsistentAnnotations`, the conclusion of `thm_type_safety` fails
already at the zero-step run: the initial configuration is not well formed at
`Θ_{P;b}`, for any zero cursor and any result type. The failing clause is
adequacy's root agreement for schemes (def:region-environment-adequacy):
`Θ(R1)` would have to be both `U` and `Nat`. -/
theorem initial_not_wf (c₀ : Cursor) (τ : Ty) :
    ¬ CfgWF P.decls P.funs (programTheta P b) b [] (initM b c₀) P.main τ := by
  rintro ⟨-, -, Sg, C, A, N, U, A', N', U', lres, -, -, -, -, hinv, -⟩
  have hsch := (hinv.2.2.2.2.2.2.2.1 fd (by simp)).1
  have h1 := hsch ⟨tU, Loc.root aL1 rR1⟩ (by simp [fd, scheme])
  have h2 := hsch ⟨tNat, Loc.root aL2 rR1⟩ (by simp [fd, scheme])
  simp only [Loc.root] at h1 h2
  rw [h1] at h2
  exact absurd (Option.some.inj h2) (by decide)

/-! ### The catalog's claim

The claim of `mechanization/examples/programs/I28.claims.json` in the shape
`SoCal.Examples.Claim.InconsistentOnly`; `SoCal.Examples.Programs.Claims` (generated) checks it
against the claims file. -/

/-- Claim `I28.rejection`: at `b`, `ConsistentAnnotations` fails (`rejected`) and the other three
conditions of `Admitted` hold (`hdecl`, `hsb`, `typable`). -/
theorem claim_rejection : Claim.InconsistentOnly P b := ⟨rejected, hdecl, hsb, typable⟩

end SoCal.Examples.Illegal.I28
