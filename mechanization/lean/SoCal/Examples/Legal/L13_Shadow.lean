/-
L13 (legal source program): a term variable shadowed by an inner `let`.

Purpose. The variable `x` is bound twice by nested `let`s. The outer `x` is
the `Z` at `L1^R`; the inner `x` is bound to `S L^R [x]`, whose argument is
the outer `x`, and the body `x` is the inner one. T-Let simply overwrites
`Γ(x)` (`Γ[x ↦ τ̂]`), and D-Let-Val's substitution for the outer `x` must
replace the `x` in the inner `let`'s bound expression and leave the inner
`let`'s body alone. A wrong substitution would give `locval(F1^R)` (the `Z`),
not `locval(L^R)` (the `S Z`), so the run below checks the scoping.
`SinglyBound` constrains atom and region binders only; variable shadowing is
allowed.

Listing: generated from `mechanization/examples/programs/L13.program.json` on
`mechanization/examples/legal/L13-shadow.md` (atoms `L` = `aL`, `L1` = `aL1`; region `R` = `rR`; variable `x` = `vx`). The program data (`decls`, `main`, `P`, `b`
and the symbols) is generated into `SoCal.Examples.Programs.L13`.

Classification: legal source program. Proved: `Admitted P b`; a five-step
run (D-LetLoc-Advance-Tags with fresh atom `F1`, D-DataConstructor,
D-Let-Val, D-DataConstructor, D-Let-Val) to `locval(L^R)`, where the first
D-Let-Val yields exactly `let x : Nat@L^R = S L^R [locval(F1^R)] in x`; final
store `[(R.ε[1], Z), (R.ε[0], S)]`; a traversal from the zero cursor reading
`S(Z)` back; `thm_type_safety` at the initial and final configurations.
-/
import SoCal.Examples.CommonSafety
import SoCal.Examples.ClaimShapes
import SoCal.Examples.Programs.L13

namespace SoCal.Examples.Legal.L13

open SoCal SoCal.Examples

/-- The fresh atom D-LetLoc-Advance-Tags picks for `L1`. -/
def aF1 : Atom := ⟨2⟩
def ρ0 : Pos := ⟨rR, []⟩

/-- `let x : Nat@L^R = S L^R [x] in x`, the inner, shadowing `let`. -/
def inner : Expr := .letE vx ⟨tNat, Loc.root aL rR⟩ (.datacon kS (Loc.root aL rR) [.var vx]) (.val (.var vx))

def body : Expr := .letE vx ⟨tNat, Loc.root aL1 rR⟩ (.datacon kZ (Loc.root aL1 rR) []) inner

/-- The generated `main` is the template `body` under its `letloc`. -/
theorem main_eq : main = .letloc (Loc.root aL1 rR) (.advTags (Loc.root aL rR) kS) body := rfl

def c0 : Cursor := .mk 0 fun _ => none

@[simp] theorem P_decls : P.decls = decls := rfl
@[simp] theorem P_funs : P.funs = [] := rfl
@[simp] theorem P_main : P.main = main := rfl
@[simp] theorem b_R : b.R = rR := rfl
@[simp] theorem b_L : b.L = aL := rfl
@[simp] theorem b_τ : b.τ = tNat := rfl

/-! ### Datatype facts (as in Adequacy/Witness.lean) -/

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

theorem hcons : ConsistentAnnotations P b := by
  intro R τ₁ τ₂ h₁ h₂
  simp [BRel, P, main, b, Expr.letregions] at h₁ h₂
  rw [h₁.2, h₂.2]

theorem hdecl : DeclaredAnnotations P b := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [P, main, Expr.letregions]
  · simp [P, main, Expr.starts, LocExpr.starts]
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
  · intro i hi; simp [P] at hi

theorem hΘ : programTheta P b rR = some tNat := programTheta_boot hcons

theorem theta_iff {R : Region} {τ : Ty} : programTheta P b R = some τ ↔ R = rR ∧ τ = tNat := by
  constructor
  · intro h
    have := brel_of_programTheta h
    simpa [BRel, P, main, body, inner, b, Expr.letregions] using this
  · rintro ⟨rfl, rfl⟩; exact hΘ

theorem regPath_iff {R : Region} {π : Path} :
    RegPath decls (programTheta P b) R π ↔ R = rR ∧ π = [] := by
  simp [RegPath, theta_iff, pathOf_iff]

theorem inDesc_iff {R : Region} {π π' : Path} :
    InDesc decls (programTheta P b) R π π' ↔ R = rR ∧ π = [] ∧ π' = [] := by
  constructor
  · rintro ⟨τR, τp, πc, h1, h2, h3, rfl⟩
    obtain ⟨rfl, rfl⟩ := theta_iff.1 h1
    obtain ⟨rfl, rfl⟩ := typeAt_iff.1 h2
    obtain rfl := (pathOf_iff _).1 h3
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨tNat, tNat, [], hΘ, .nil _, .nil _, rfl⟩

theorem hzero : IsZeroCursor P.decls b.τ c0 :=
  .mk _ _ (fun _ => tNat) (fun κ => by simpa using not_inFac κ : ∀ κ, _ ↔ InFac decls tNat κ)
    (by simp) (by simp)

attribute [local simp] regPath_iff inDesc_iff typeAt_iff pathOf_iff theta_iff hΘ

local macro "wsimp" : tactic => `(tactic| simp [ρ0, Loc.root, rootFamily, bootA, constFam,
  famDescUpdate, AEnv.set, Function.update_apply, InFieldLinks, LocExpr.IsAdvField, aL, aL1,
  rR, Loc.mk.injEq, Pos.mk.injEq, AtomFreshEnvs, TEnv.atoms, LocSet.atoms, CEnv.atoms,
  AEnv.atoms, locAtoms, LocExpr.locs, AObs])

/-! ### The T-Program derivation

The derivation is the witness's Program 2 derivation with the `case` replaced
by T-Var: the inner T-Let types `S L^R [x]` with `Γ(x) = Nat@L1^R` (the outer
`x`), and its body `x` with `Γ[x ↦ Nat@L^R](x) = Nat@L^R` (the inner one). -/

theorem hprog : ∃ A' N' U', Nonempty
    (ProgType (programTheta P b) P b.R b.L A' N' U' ⟨tNat, Loc.root aL rR⟩) := by
  refine ⟨_, _, _, ⟨ProgType.tProg _ _ _ _ tNat wfDecl (fun i => absurd i.2 (by simp))
    List.nodup_nil ⟨by simp, by simp [main, Expr.locvals, Val.locvals]⟩ hΘ
    (HasType.tAdvTags (fun _ => none) ∅
      (Function.update (fun _ => none) (Loc.root aL rR) (some (.start rR tNat)))
      (bootA P.decls (programTheta P b) rR aL) (rootFamily P.decls (programTheta P b) aL rR) ∅
      _ _ _ aL1 aL aL ρ0 kS tNat tNat [tNat] (constFam P.decls (programTheta P b) rR aL) body
      ⟨tNat, Loc.root aL rR⟩
      (by wsimp) (by wsimp) hΘ (.nil _) inC_S (by decide)
      ⟨rfl, by wsimp, 0, fun _ => aL, rfl, rfl, fun i h1 h2 => absurd h2 (by omega)⟩
      ⟨by omega, rfl, fun _ => aL, rfl, rfl, fun k h1 h2 => absurd h2 (by simp; omega)⟩
      (fun κ π' h => absurd ((pathOf_iff _).1 h) (by simp))
      ?hfresh ?hN'' (by wsimp) (by wsimp)
      (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vx tNat (Loc.root aL1 rR) _ _ _
        (HasType.tData _ _ _ _ _ _ kZ aL1 ρ0 [] tNat tNat [] (fun _ => aL1) (fun _ => aL1)
          (famDescUpdate P.decls (programTheta P b) (constFam P.decls (programTheta P b) rR aL)
            rR [] aL1)
          inC_Z hΘ (.nil _) rfl rfl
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
        (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vx tNat (Loc.root aL rR) _ _ _
          (HasType.tData _ _ _ _ _ _ kS aL ρ0 [.var vx] tNat tNat [tNat] (fun _ => aL) (fun _ => aL1)
            (famDescUpdate P.decls (programTheta P b)
              (famDescUpdate P.decls (programTheta P b) (constFam P.decls (programTheta P b) rR aL)
                rR [] aL1) rR [] aL1)
            inC_S hΘ (.nil _) rfl rfl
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
              | ⟨0, _⟩ => HasType.tVar _ _ _ _ _ _ vx tNat tNat (Loc.root aL1 rR) (by simp)
                    (by simp) hΘ (.nil _)
              | ⟨n + 1, h⟩ => absurd h (by simp)))
          (HasType.tVar _ _ _ _ _ _ vx tNat tNat (Loc.root aL rR) (by simp) (by simp) hΘ
            (.nil _)))))
    ?hdisch ?hroot⟩⟩
  case hN'' => wsimp
  case hdisch => ext ⟨a, r, p⟩; wsimp; intro h1 h2 h3; simp [h1, h2, h3]
  case hfresh =>
    refine ⟨by wsimp, by wsimp, by wsimp, ?_, ?_, by wsimp⟩
    · rintro ⟨R, F, π, hA, hF⟩
      unfold bootA at hA
      split_ifs at hA
      cases hA
      unfold constFam at hF
      split_ifs at hF
      simp [aL, aL1] at hF
    · rintro ⟨l, hl, he⟩
      simp [rootFamily] at hl
      rw [hl.1] at he
      simp [aL, aL1] at he
  case hroot => wsimp

theorem typable : Typable P b := by
  obtain ⟨A', N', U', h⟩ := hprog
  exact ⟨A', N', U', _, h⟩

theorem admitted : Admitted P b := ⟨hcons, hdecl, hsb, typable⟩

/-! ### The run: five steps -/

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

def M0 : MEnv := initM b c0
/-- After D-LetLoc-Advance-Tags: `{L^R ↦ ⟨0⟩, F1^R ↦ ⟨1⟩}`. -/
def M1 : MEnv := Function.update M0 ⟨aF1, ρ0⟩ (some c0.tagNext)

def S1 : Store := [(⟨ρ0, 1⟩, kZ)]
def SFin : Store := [(⟨ρ0, 1⟩, kZ), (⟨ρ0, 0⟩, kS)]
def eFin : Expr := .val (.locval (Loc.root aL rR))

/-- The term after the first D-Let-Val (for the outer `x`): the `x` of the
inner `let`'s bound expression is replaced, the inner body `x` is not. -/
def eShadow : Expr :=
  .letE vx ⟨tNat, Loc.root aL rR⟩ (.datacon kS (Loc.root aL rR) [.locval (Loc.root aF1 rR)])
    (.val (.var vx))

theorem notin_M0_atoms {a : Atom} (ha : a ≠ aL) : a ∉ M0.atoms := by
  rintro ⟨l, hl, he⟩
  by_cases h : l = Loc.root aL rR
  · subst h; exact ha he.symm
  · simp [M0, initM, Function.update_of_ne h] at hl

/-- D-Let-Val for the outer `x` respects the shadowing. -/
theorem subst_outer :
    inner.subst1 vx (.locval (Loc.root aF1 rR)) = eShadow := by
  simp [inner, eShadow, Expr.subst1, Expr.substV, Val.substV, vecSubst, dropVars, rangeVars,
    Expr.freeVars, Val.vars, renameBinders, overlay]

/-- The run, in exactly 5 steps. -/
theorem run_steps : SoCal.Exec.NSteps P.decls P.funs 5 (programTheta P b) [] (initM b c0) P.main
    (programTheta P b) SFin M1 eFin := by
  -- 1. D-LetLoc-Advance-Tags, fresh atom `F1`
  refine ns_cons ⟨Step.ctx .hole _ _ _ main _ _ _ _
    (BStep.letLocTags (programTheta P b) [] M0 aL1 aL ρ0 kS body aF1 c0
      ⟨[], [], tNat, tNat, c0, rfl, rfl, hΘ, .nil _, .nil _, rfl⟩
      ⟨notin_M0_atoms (by decide), by decide, by simp [funsAtoms]⟩ (by open_atom))⟩
    (e₁' := .letE vx ⟨tNat, Loc.root aF1 rR⟩ (.datacon kZ (Loc.root aF1 rR) []) inner)
    (by simp [Ctx.fill, AtomRen.expr, body, inner, Expr.mapLocs, AtomRen.loc, Loc.mapAtom,
      Atom.rename, Loc.root, LTy.mapLoc, Val.mapLocs, aL, aL1, aF1]) ?_
  -- 2. D-DataConstructor `Z` at `F1^R`, under the outer `let x`
  refine ns_cons ⟨Step.ctx (.letC vx ⟨tNat, Loc.root aF1 rR⟩ .hole _) _ _ _
    (.datacon kZ (Loc.root aF1 rR) []) _ _ _ _
    (BStep.dataCon (programTheta P b) [] M1 kZ (Loc.root aF1 rR) [] 1 (fun _ => none)
      ⟨[], [], tNat, tNat, c0.tagNext, by simp [M1, Loc.root, ρ0], rfl, hΘ, .nil _, .nil _, rfl⟩)⟩
    rfl ?_
  -- 3. D-Let-Val for the outer `x`
  refine ns_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))⟩
    (e₁' := eShadow) subst_outer ?_
  -- 4. D-DataConstructor `S` at `L^R`, under the inner `let x`
  refine ns_cons ⟨Step.ctx (.letC vx ⟨tNat, Loc.root aL rR⟩ .hole _) _ _ _
    (.datacon kS (Loc.root aL rR) [.locval (Loc.root aF1 rR)]) _ _ _ _
    (BStep.dataCon (programTheta P b) S1 M1 kS (Loc.root aL rR) _ 0 (fun _ => none)
      ⟨[], [], tNat, tNat, c0, by simp [M1, M0, initM, Loc.root, ρ0, aL, aF1], rfl, hΘ, .nil _,
        .nil _, rfl⟩)⟩
    rfl ?_
  -- 5. D-Let-Val for the inner `x`
  exact ns_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))⟩
    (e₁' := eFin) (by simp [Ctx.fill, Expr.subst1, Expr.substV, Val.substV, vecSubst, eFin])
    (.zero _ _ _ _)

theorem run : MultiStep P.decls P.funs (programTheta P b) [] (initM b c0) P.main
    (programTheta P b) SFin M1 eFin :=
  run_steps.multi

/-- The final store: `Z` at `R.ε[1]`, then `S` at `R.ε[0]`. -/
theorem final_store : SFin = [(⟨⟨rR, []⟩, 1⟩, kZ), (⟨⟨rR, []⟩, 0⟩, kS)] := rfl

theorem isCursor0 : IsCursor decls tNat c0 :=
  .mk _ _ _ (fun _ => tNat) (fun κ => by simpa using not_inFac κ) (by simp) (by simp)

theorem isCursor1 : IsCursor decls tNat (.mk 1 fun _ => none) :=
  .mk _ _ _ (fun _ => tNat) (fun κ => by simpa using not_inFac κ) (by simp) (by simp)

/-- The traversal of the `Z` at `R.ε[1]`. -/
def vwfZ : VWF decls SFin ρ0 (.mk 1 fun _ => none) tNat (.mk 2 fun _ => none) :=
  VWF.data ρ0 1 (fun _ => none) tNat kZ [] 0 0 (fun _ => .mk 1 fun _ => none)
    (fun j => j.elim0) (fun j => j.elim0) (fun _ => .mk 2 fun _ => none) isCursor1 ⟨0, rfl⟩ inC_Z
    rfl rfl rfl (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) rfl (fun k => k.elim0)

/-- The traversal of `Nat` from the zero cursor at `R.ε` over the final store. -/
def vwfResult : VWF decls SFin ρ0 c0 tNat (.mk 2 fun _ => none) :=
  VWF.data ρ0 0 (fun _ => none) tNat kS [tNat] 0 1 (fun _ => c0)
    (fun j => j.elim0) (fun j => j.elim0) (fun k => .mk (k.1 + 1) fun _ => none) isCursor0
    ⟨1, rfl⟩ inC_S nf_S.symm rfl rfl (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) rfl
    (fun k => match k with | ⟨0, _⟩ => vwfZ)

theorem result_reads : Nonempty (VWF decls SFin ρ0 c0 tNat (.mk 2 fun _ => none)) := ⟨vwfResult⟩

/-- The traversal reads exactly `R.ε[0]` and `R.ε[1]`, which hold `S` and `Z`:
the result at `L^R` is `S(Z)`. -/
theorem result_tags :
    vwfResult.reads = {⟨ρ0, 0⟩, ⟨ρ0, 1⟩} ∧ Holds SFin ρ0 0 kS ∧ Holds SFin ρ0 1 kZ := by
  refine ⟨?_, ⟨1, rfl⟩, ⟨0, rfl⟩⟩
  ext a
  simp [vwfResult, vwfZ, VWF.reads, Set.mem_iUnion, Fin.exists_fin_one]

/-! ### Type safety, instantiated -/

theorem safe_initial : CfgWF P.decls P.funs (programTheta P b) b [] (initM b c0) P.main tNat := by
  obtain ⟨A', N', U', ⟨Dp⟩⟩ := hprog
  exact (thm_type_safety hcons hdecl hsb Dp hzero (.refl _ _ _ _)).2.1

theorem safe_final : Theta.Ext (programTheta P b) (programTheta P b) ∧
    CfgWF P.decls P.funs (programTheta P b) b SFin M1 eFin tNat ∧ eFin.IsVal := by
  obtain ⟨A', N', U', ⟨Dp⟩⟩ := hprog
  have h := thm_type_safety hcons hdecl hsb Dp hzero run
  exact ⟨h.1, h.2.1, trivial⟩

/-! ### The catalog's claims

Each theorem below states one claim of `mechanization/examples/programs/L13.claims.json` in the
shape `SoCal.Examples.Claim` gives its kind; `SoCal.Examples.Programs.Claims` (generated) checks it
against the claims file. Admission is `admitted` itself. -/

section claims

open SoCal.Exec

/-- Claim `L13.execution`: the run `run_steps` reaches `locval(L^R)` in exactly 5 steps; its final
store `SFin` (`final_store`) has these events, all at `R`, writes no address twice, and reads `S(Z)`
(`vwfResult`): one final configuration. -/
theorem claim_execution : Claim.ExecStepsStore P b 5 2
    [(⟨⟨rR, []⟩, 1⟩, kZ), (⟨⟨rR, []⟩, 0⟩, kS)]
    (.node kS [.node kZ []]) :=
  ⟨c0, hzero, _, _, _, run_steps, rfl, rfl, by decide, _, vwfResult, rfl⟩

/-- Claim `L13.type-safety`: `thm_type_safety` from the initial configuration (`safe_initial`
and `safe_final` are its instances at the first and last configurations of `run`). -/
theorem claim_type_safety : Claim.TypeSafety P b := Claim.TypeSafety.of_admitted admitted hzero

end claims

end SoCal.Examples.Legal.L13
