/-
Non-vacuity witness for `thm_type_safety`: a concrete program satisfying every
hypothesis of the exported type-safety theorem, together with a concrete
multi-step run, all kernel-checked.
-/
import SoCal.Results.InitialCfg
import SoCal.Results.Progress
import SoCal.Examples.Programs.Witness

namespace SoCal.Witness

open SoCal

/-! ### Program 1: `data Nat = Z | S Nat`, main builds `S Z`

The source programs `P1`, `P2`, `P3`, their parts and symbols, and the bootstrap `b1` are generated
from the canonical example files of L02, L03 and L04 into `SoCal.Examples.Programs.Witness` (the
same namespace, `SoCal.Witness`). This module keeps the run-time names (the fresh atoms `aL2`,
`aF1`, `aF2`, the position `ρ0`, the cursor `c0`), the intermediate configurations and the proofs. -/

/-- The fresh atom of `P1`'s run (for `L1`). -/
def aL2 : Atom := ⟨2⟩
def ρ0 : Pos := ⟨rR, []⟩

def c0 : Cursor := .mk 0 fun _ => none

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

theorem hcons : ConsistentAnnotations P1 b1 := by
  intro R τ₁ τ₂ h₁ h₂
  simp [BRel, P1, main1, body1, b1, Expr.letregions] at h₁ h₂
  rw [h₁.2, h₂.2]

theorem hdecl : DeclaredAnnotations P1 b1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [P1, main1, body1, Expr.letregions]
  · simp [P1, main1, body1, Expr.starts, LocExpr.starts]
  · simp [P1]
  · exact ⟨_, List.mem_singleton_self _, rfl⟩

theorem hsb : SinglyBound P1.main P1.funs b1.L b1.R := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro ab hab
    simp [P1, main1, body1, Expr.atomBinders] at hab
    subst hab
    decide
  · intro rb hrb
    simp [P1, main1, body1, Expr.regionBinders] at hrb
  · intro i hi; simp [P1] at hi

theorem hΘ : programTheta P1 b1 rR = some tNat := programTheta_boot hcons

theorem hzero : IsZeroCursor P1.decls b1.τ c0 :=
  .mk _ _ (fun _ => tNat) (fun κ => by simpa using not_inFac κ : ∀ κ, _ ↔ InFac decls tNat κ) (by simp) (by simp)


/-! ### Facts about `Θ_{P1;b1}` -/

@[simp] theorem P1_decls : P1.decls = decls := rfl
@[simp] theorem P1_funs : P1.funs = [] := rfl
@[simp] theorem P1_main : P1.main = main1 := rfl
@[simp] theorem b1_R : b1.R = rR := rfl
@[simp] theorem b1_L : b1.L = aL := rfl
@[simp] theorem b1_τ : b1.τ = tNat := rfl

theorem theta_iff {R : Region} {τ : Ty} : programTheta P1 b1 R = some τ ↔ R = rR ∧ τ = tNat := by
  constructor
  · intro h
    have := brel_of_programTheta h
    simpa [BRel, P1, main1, body1, b1, Expr.letregions] using this
  · rintro ⟨rfl, rfl⟩; exact hΘ

theorem typeAt_iff {π : Path} {τ : Ty} : TypeAt decls tNat π τ ↔ π = [] ∧ τ = tNat := by
  constructor
  · rintro (_ | ⟨_, _, _, _, _, h, _, _⟩)
    · exact ⟨rfl, rfl⟩
    · exact absurd h (not_inFac _)
  · rintro ⟨rfl, rfl⟩; exact .nil _

theorem regPath_iff {R : Region} {π : Path} :
    RegPath decls (programTheta P1 b1) R π ↔ R = rR ∧ π = [] := by
  simp [RegPath, theta_iff, pathOf_iff]

theorem inDesc_iff {R : Region} {π π' : Path} :
    InDesc decls (programTheta P1 b1) R π π' ↔ R = rR ∧ π = [] ∧ π' = [] := by
  constructor
  · rintro ⟨τR, τp, πc, h1, h2, h3, rfl⟩
    obtain ⟨rfl, rfl⟩ := theta_iff.1 h1
    obtain ⟨rfl, rfl⟩ := typeAt_iff.1 h2
    obtain rfl := (pathOf_iff _).1 h3
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨tNat, tNat, [], hΘ, .nil _, .nil _, rfl⟩

attribute [local simp] regPath_iff inDesc_iff typeAt_iff pathOf_iff theta_iff hΘ


/-! ### The T-Program derivation -/

theorem inC_S : InCtors decls tNat kS [tNat] := (inCtors_iff _ _ _).2 ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
theorem inC_Z : InCtors decls tNat kZ [] := (inCtors_iff _ _ _).2 ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩

@[simp] theorem nf_S : numFactored [tNat] tNat = 0 := by decide
@[simp] theorem nf_Z : numFactored [] tNat = 0 := rfl

local macro "wsimp" : tactic => `(tactic| simp [ρ0, Loc.root, rootFamily, bootA, constFam,
  famDescUpdate, AEnv.set, Function.update_apply, InFieldLinks, LocExpr.IsAdvField, aL, aL1,
  aL2, rR, Loc.mk.injEq, Pos.mk.injEq, AtomFreshEnvs, TEnv.atoms, LocSet.atoms, CEnv.atoms,
  AEnv.atoms, locAtoms, LocExpr.locs, AObs] )

theorem hprog : ∃ A' N' U', Nonempty
    (ProgType (programTheta P1 b1) P1 b1.R b1.L A' N' U' ⟨tNat, Loc.root aL rR⟩) := by
  refine ⟨_, _, _, ⟨ProgType.tProg _ _ _ _ tNat wfDecl (fun i => absurd i.2 (by simp)) List.nodup_nil
    ⟨by simp, by simp [main1, body1, Expr.locvals, Val.locvals]⟩ hΘ
    (HasType.tAdvTags (fun _ => none) ∅
      (Function.update (fun _ => none) (Loc.root aL rR) (some (.start rR tNat)))
      (bootA P1.decls (programTheta P1 b1) rR aL) (rootFamily P1.decls (programTheta P1 b1) aL rR) ∅
      _ _ _ aL1 aL aL ρ0 kS tNat tNat [tNat] (constFam P1.decls (programTheta P1 b1) rR aL) body1
      ⟨tNat, Loc.root aL rR⟩
      (by wsimp) (by wsimp) hΘ (.nil _) inC_S (by decide)
      ⟨rfl, by wsimp, 0, fun _ => aL, rfl, rfl, fun i h1 h2 => absurd h2 (by omega)⟩
      ⟨by omega, rfl, fun _ => aL, rfl, rfl, fun k h1 h2 => absurd h2 (by simp; omega)⟩
      (fun κ π' h => absurd ((pathOf_iff _).1 h) (by simp))
      ?hfresh ?hN'' (by wsimp) (by wsimp)
      (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vx tNat (Loc.root aL1 rR) _ _ _
        (HasType.tData _ _ _ _ _ _ kZ aL1 ρ0 [] tNat tNat [] (fun _ => aL1) (fun _ => aL1)
          (famDescUpdate P1.decls (programTheta P1 b1) (constFam P1.decls (programTheta P1 b1) rR aL)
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
        (HasType.tData _ _ _ _ _ _ kS aL ρ0 [.var vx] tNat tNat [tNat] (fun _ => aL) (fun _ => aL1)
          (famDescUpdate P1.decls (programTheta P1 b1)
            (famDescUpdate P1.decls (programTheta P1 b1) (constFam P1.decls (programTheta P1 b1) rR aL)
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
            | ⟨n + 1, h⟩ => absurd h (by simp)))))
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


/-! ### The run: four steps -/

/-- The initial location map `{L^R ↦ c₀}`. -/
def M0 : MEnv := Function.update (fun _ => none) (Loc.root aL rR) (some c0)
/-- After D-LetLoc-Advance-Tags with fresh atom `L2`: `{L^R ↦ c₀, L2^R ↦ tagNext(c₀)}`. -/
def M1 : MEnv := Function.update M0 ⟨aL2, ρ0⟩ (some c0.tagNext)

/-- `body1` with `L1` renamed to `L2`. -/
def body2 : Expr :=
  .letE vx ⟨tNat, Loc.root aL2 rR⟩ (.datacon kZ (Loc.root aL2 rR) [])
    (.datacon kS (Loc.root aL rR) [.var vx])
def e2 : Expr :=
  .letE vx ⟨tNat, Loc.root aL2 rR⟩ (.val (.locval (Loc.root aL2 rR)))
    (.datacon kS (Loc.root aL rR) [.var vx])
def e3 : Expr := .datacon kS (Loc.root aL rR) [.locval (Loc.root aL2 rR)]
def eFin : Expr := .val (.locval (Loc.root aL rR))

def S2 : Store := [] ++ [(⟨ρ0, 1⟩, kZ)]
def SFin : Store := S2 ++ [(⟨ρ0, 0⟩, kS)]

theorem M0_boot : Function.update (fun _ => none) (Loc.root b1.L b1.R) (some c0) = M0 := rfl

theorem ren_body1 : AtomRen.expr aL1 aL2 body1 = body2 := by
  simp [AtomRen.expr, body1, body2, Expr.mapLocs, AtomRen.loc, Loc.mapAtom, Atom.rename, Loc.root,
    LTy.mapLoc, Val.mapLocs, aL, aL1, aL2]

theorem subst_e2 : (Expr.datacon kS (Loc.root aL rR) [.var vx]).subst1 vx (.locval (Loc.root aL2 rR)) = e3 := by
  simp [Expr.subst1, Expr.substV, Val.substV, vecSubst, e3]

theorem step1 : Nonempty (Step P1.decls P1.funs (programTheta P1 b1) [] M0 main1
    (programTheta P1 b1) [] M1 body2) := by
  rw [← ren_body1]
  exact ⟨Step.ctx .hole _ _ _ main1 _ _ _ _
    (BStep.letLocTags (programTheta P1 b1) [] M0 aL1 aL ρ0 kS body1 aL2 c0
      ⟨[], [], tNat, tNat, c0, rfl, rfl, hΘ, .nil _, .nil _, rfl⟩
      ⟨by rintro ⟨l, hl, he⟩
          by_cases h : l = Loc.root aL rR
          · subst h; simp [Loc.root, aL, aL2] at he
          · simp [M0, Function.update_of_ne h] at hl,
       by decide, by simp [funsAtoms]⟩ (by open_atom))⟩

theorem step2 : Nonempty (Step P1.decls P1.funs (programTheta P1 b1) [] M1 body2
    (programTheta P1 b1) S2 M1 e2) :=
  ⟨Step.ctx (.letC vx ⟨tNat, Loc.root aL2 rR⟩ .hole (.datacon kS (Loc.root aL rR) [.var vx])) _ _ _
    (.datacon kZ (Loc.root aL2 rR) []) _ _ _ _
    (BStep.dataCon (programTheta P1 b1) [] M1 kZ (Loc.root aL2 rR) [] 1 (fun _ => none)
      ⟨[], [], tNat, tNat, c0.tagNext, by simp [M1, Loc.root, ρ0], rfl, hΘ, .nil _, .nil _, rfl⟩)⟩

theorem step3 : Nonempty (Step P1.decls P1.funs (programTheta P1 b1) S2 M1 e2
    (programTheta P1 b1) S2 M1 e3) := by
  rw [← subst_e2]
  exact ⟨Step.ctx .hole _ _ _ e2 _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))⟩

theorem step4 : Nonempty (Step P1.decls P1.funs (programTheta P1 b1) S2 M1 e3
    (programTheta P1 b1) SFin M1 eFin) :=
  ⟨Step.ctx .hole _ _ _ e3 _ _ _ _
    (BStep.dataCon (programTheta P1 b1) S2 M1 kS (Loc.root aL rR) _ 0 (fun _ => none)
      ⟨[], [], tNat, tNat, c0, by simp [M1, M0, Loc.root, ρ0, aL, aL2], rfl, hΘ, .nil _, .nil _, rfl⟩)⟩

theorem run : MultiStep P1.decls P1.funs (programTheta P1 b1) [] M0 P1.main
    (programTheta P1 b1) SFin M1 eFin := by
  obtain ⟨s1⟩ := step1; obtain ⟨s2⟩ := step2; obtain ⟨s3⟩ := step3; obtain ⟨s4⟩ := step4
  exact .step _ _ _ _ _ _ _ _ _ _ _ _ s1 <| .step _ _ _ _ _ _ _ _ _ _ _ _ s2 <|
    .step _ _ _ _ _ _ _ _ _ _ _ _ s3 <| .step _ _ _ _ _ _ _ _ _ _ _ _ s4 <| .refl _ _ _ _


/-! ### Applying the exported theorems -/

/-- `thm_type_safety` at the initial configuration (the zero-step run). -/
theorem safety_initial :
    Theta.Ext (programTheta P1 b1) (programTheta P1 b1) ∧
      CfgWF P1.decls P1.funs (programTheta P1 b1) b1 [] M0 main1 tNat ∧
      (main1.IsVal ∨ ∃ (Θ₁ : Theta) (S₁ : Store) (M₁ : MEnv) (e₁ : Expr),
        Theta.Ext (programTheta P1 b1) Θ₁ ∧
          Nonempty (Step P1.decls P1.funs (programTheta P1 b1) [] M0 main1 Θ₁ S₁ M₁ e₁)) := by
  obtain ⟨A', N', U', ⟨Dp⟩⟩ := hprog
  exact thm_type_safety hcons hdecl hsb Dp hzero (.refl _ _ _ _)

/-- `thm_type_safety` at the end of the four-step run. -/
theorem safety_final :
    Theta.Ext (programTheta P1 b1) (programTheta P1 b1) ∧
      CfgWF P1.decls P1.funs (programTheta P1 b1) b1 SFin M1 eFin tNat ∧
      (eFin.IsVal ∨ ∃ (Θ₁ : Theta) (S₁ : Store) (M₁ : MEnv) (e₁ : Expr),
        Theta.Ext (programTheta P1 b1) Θ₁ ∧
          Nonempty (Step P1.decls P1.funs (programTheta P1 b1) SFin M1 eFin Θ₁ S₁ M₁ e₁)) := by
  obtain ⟨A', N', U', ⟨Dp⟩⟩ := hprog
  exact thm_type_safety hcons hdecl hsb Dp hzero run

/-- `thm_progress` at the initial configuration: the main expression is not a
value, so it steps. -/
theorem progress_initial :
    ¬ main1.IsVal ∧ ∃ (Θ₁ : Theta) (S₁ : Store) (M₁ : MEnv) (e₁ : Expr),
      Theta.Ext (programTheta P1 b1) Θ₁ ∧
        Nonempty (Step P1.decls P1.funs (programTheta P1 b1) [] M0 main1 Θ₁ S₁ M₁ e₁) := by
  have hnv : ¬ main1.IsVal := by simp [main1, Expr.IsVal]
  refine ⟨hnv, ?_⟩
  rcases thm_progress b1 safety_initial.2.1 with h | h
  · exact absurd h hnv
  · exact h

/-- Non-vacuity of `thm_type_safety`: every hypothesis holds for the concrete
program `P1` at the bootstrap `b1`, a concrete four-step run reaches the value
`locval(L^R)`, and there the configuration is well formed (`CfgWF`). -/
theorem witness_nonvacuous :
    ConsistentAnnotations P1 b1 ∧ DeclaredAnnotations P1 b1 ∧
      SinglyBound P1.main P1.funs b1.L b1.R ∧
      (∃ (A' : AEnv) (N' U' : LocSet),
        Nonempty (ProgType (programTheta P1 b1) P1 b1.R b1.L A' N' U' ⟨tNat, Loc.root aL rR⟩)) ∧
      IsZeroCursor P1.decls b1.τ c0 ∧
      MultiStep P1.decls P1.funs (programTheta P1 b1) []
        (Function.update (fun _ => none) (Loc.root b1.L b1.R) (some c0)) P1.main
        (programTheta P1 b1) SFin M1 (.val (.locval (Loc.root aL rR))) ∧
      CfgWF P1.decls P1.funs (programTheta P1 b1) b1 SFin M1 (.val (.locval (Loc.root aL rR))) tNat ∧
      (Expr.val (.locval (Loc.root aL rR))).IsVal ∧
      ¬ P1.main.IsVal :=
  ⟨hcons, hdecl, hsb, hprog, hzero, run, safety_final.2.1, trivial, progress_initial.1⟩


/-! ### Program 2: build `S Z`, then `case` on it

```
letloc L1^R = advanceTags L^R for S in
let x : Nat@L1^R = Z L1^R [] in
let y : Nat@L^R = S L^R [x] in
case y of { Z → y ; S (z : Nat@L3^R) → y }
```
-/

/-- The fresh atoms of `P2`'s run (for `L1` and for the clause binder's `L3`). -/
def aF1 : Atom := ⟨3⟩
def aF2 : Atom := ⟨4⟩

@[simp] theorem P2_decls : P2.decls = decls := rfl
@[simp] theorem P2_funs : P2.funs = [] := rfl
@[simp] theorem P2_main : P2.main = main2 := rfl

theorem brel2 : BRel P2 b1 = BRel P1 b1 := by
  funext R τ
  simp [BRel, P1, P2, main1, main2, body1, body2B, pats2, Expr.letregions, Pat.listLetregions,
    Pat.letregions]

theorem theta2 : programTheta P2 b1 = programTheta P1 b1 := by
  unfold programTheta; rw [brel2]

theorem hcons2 : ConsistentAnnotations P2 b1 := by
  unfold ConsistentAnnotations; rw [brel2]; exact hcons

theorem hdecl2 : DeclaredAnnotations P2 b1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [P2, main2, body2B, pats2, Expr.letregions, Pat.listLetregions, Pat.letregions]
  · simp [P2, main2, body2B, pats2, Expr.starts, LocExpr.starts, Pat.listStarts, Pat.starts]
  · simp [P2]
  · exact ⟨_, List.mem_singleton_self _, rfl⟩

theorem hsb2 : SinglyBound P2.main P2.funs b1.L b1.R := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro ab hab
    simp [P2, main2, body2B, pats2, Expr.atomBinders, Pat.listAtomBinders, Pat.atomBinders] at hab
    rcases hab with rfl | rfl <;> decide
  · intro rb hrb
    simp [P2, main2, body2B, pats2, Expr.regionBinders, Pat.listRegionBinders,
      Pat.regionBinders] at hrb
  · intro i hi; simp [P2] at hi

theorem hzero2 : IsZeroCursor P2.decls b1.τ c0 := hzero

/-- The `case` subderivation, at any environments where `y : Nat@L^R`, `L^R ∈ Σ`
and the clause binder's atom `L3` is fresh. -/
noncomputable def caseDeriv (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet)
    (hΓ : Γ vy = some ⟨tNat, Loc.root aL rR⟩) (hS : Loc.root aL rR ∈ Sg)
    (hfresh : AtomFreshEnvs aL3 Γ Sg C A N U) :
    HasType P1.decls P1.funs (programTheta P1 b1)
      ⟨Γ, Sg, C, A, N, U, A, N, U, .case (.var vy) pats2, ⟨tNat, Loc.root aL rR⟩⟩ :=
  HasType.tCase Γ Sg C A N U A N U (.var vy) tNat (Loc.root aL rR) pats2 ⟨tNat, Loc.root aL rR⟩
    (HasType.tVar _ _ _ _ _ _ vy tNat tNat _ hΓ hS hΘ (.nil _))
    (by decide)
    (fun K' τs' h => by
      rw [P1_decls, inCtors_iff] at h
      rcases h with ⟨-, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
      · exact ⟨_, List.mem_cons_self .., rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl⟩)
    (fun i => match i with
      | ⟨0, _⟩ =>
        PatType.tPat tNat (Loc.root aL rR) Γ Sg C A N U A N U kZ [] (.val (.var vy))
          ⟨tNat, Loc.root aL rR⟩ [] inC_Z rfl (fun i hi => absurd hi (by simp)) (by simp)
          List.nodup_nil List.nodup_nil (by simp)
          (HasType.tVar _ _ _ _ _ _ vy tNat tNat _ (by simpa [TEnv.extend] using hΓ)
            (Or.inl hS) hΘ (.nil _))
      | ⟨1, _⟩ =>
        PatType.tPat tNat (Loc.root aL rR) Γ Sg C A N U A N U kS [(vz, ⟨tNat, ⟨aL3, ρ0⟩⟩)]
          (.val (.var vy)) ⟨tNat, Loc.root aL rR⟩ [tNat] inC_S rfl
          (fun i hi _ => by
            simp at hi; subst hi; simp [Loc.root, ρ0])
          (by simpa using hfresh) (by simp) (by simp)
          (by simp [Loc.root, ρ0, aL, aL3])
          (HasType.tVar _ _ _ _ _ _ vy tNat tNat _
            (by simpa [TEnv.extend, Function.update_apply, vy, vz] using hΓ)
            (Or.inl hS) hΘ (.nil _))
      | ⟨n + 2, h⟩ => absurd h (by simp [pats2]))

/-! ### The T-Program derivation for Program 2 -/

/-- Every atom a family holds is `L` or `L1`. -/
def GoodFam (F : Path → Option Atom) : Prop := ∀ π a, F π = some a → a = aL ∨ a = aL1

theorem goodFam_all (F : Path → Option Atom) (π : Path) (h : GoodFam F) {a : Atom} (hF : F π = some a) :
    a = aL ∨ a = aL1 := h π a hF

theorem goodFam_const : GoodFam (constFam decls (programTheta P1 b1) rR aL) := by
  intro π a h; unfold constFam at h; split_ifs at h; cases h; exact Or.inl rfl

theorem goodFam_fdu {F : Path → Option Atom} {L : Atom} (hF : GoodFam F) (hL : L = aL ∨ L = aL1) :
    GoodFam (famDescUpdate decls (programTheta P1 b1) F rR [] L) := by
  intro π a h; unfold famDescUpdate at h; split_ifs at h
  · cases h; exact hL
  · exact hF π a h


theorem hprog2 : ∃ A' N' U', Nonempty
    (ProgType (programTheta P2 b1) P2 b1.R b1.L A' N' U' ⟨tNat, Loc.root aL rR⟩) := by
  rw [theta2]
  refine ⟨_, _, _, ⟨ProgType.tProg _ _ _ _ tNat wfDecl (fun i => absurd i.2 (by simp)) List.nodup_nil
    ⟨by simp, by simp [main2, body2B, pats2, Expr.locvals, Val.locvals, Pat.listLocvals, Pat.locvals]⟩ hΘ
    (HasType.tAdvTags (fun _ => none) ∅
      (Function.update (fun _ => none) (Loc.root aL rR) (some (.start rR tNat)))
      (bootA P2.decls (programTheta P1 b1) rR aL) (rootFamily P2.decls (programTheta P1 b1) aL rR) ∅
      _ _ _ aL1 aL aL ρ0 kS tNat tNat [tNat] (constFam P2.decls (programTheta P1 b1) rR aL) body2B
      ⟨tNat, Loc.root aL rR⟩
      (by wsimp) (by wsimp) hΘ (.nil _) inC_S (by decide)
      ⟨rfl, by wsimp, 0, fun _ => aL, rfl, rfl, fun i h1 h2 => absurd h2 (by omega)⟩
      ⟨by omega, rfl, fun _ => aL, rfl, rfl, fun k h1 h2 => absurd h2 (by simp; omega)⟩
      (fun κ π' h => absurd ((pathOf_iff _).1 h) (by simp))
      ?hfresh ?hN'' (by wsimp) (by wsimp)
      (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vx tNat (Loc.root aL1 rR) _ _ _
        (HasType.tData _ _ _ _ _ _ kZ aL1 ρ0 [] tNat tNat [] (fun _ => aL1) (fun _ => aL1)
          (famDescUpdate P2.decls (programTheta P1 b1) (constFam P2.decls (programTheta P1 b1) rR aL)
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
        (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vy tNat (Loc.root aL rR) _ _ _
          (HasType.tData _ _ _ _ _ _ kS aL ρ0 [.var vx] tNat tNat [tNat] (fun _ => aL) (fun _ => aL1)
            (famDescUpdate P2.decls (programTheta P1 b1)
              (famDescUpdate P2.decls (programTheta P1 b1) (constFam P2.decls (programTheta P1 b1) rR aL)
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
          (caseDeriv _ _ _ _ _ _ (by simp [vx, vy]) (by simp) ?hfresh3))))
    ?hdisch ?hroot⟩⟩
  case hN'' => wsimp
  case hdisch => ext ⟨a, r, p⟩; wsimp; intro h1 h2 h3; simp [h1, h2, h3]
  case hfresh3 =>
    refine ⟨?_, by wsimp; decide, ?_, ?_, ?_, by wsimp; decide⟩
    · rintro ⟨x, t, h, he⟩
      simp only [Function.update_apply] at h
      split_ifs at h <;> cases h <;> simp [Loc.root, aL, aL1, aL3] at he
    · rintro ⟨l, le, h, he⟩
      simp only [Function.update_apply] at h
      split_ifs at h with h1 h2 <;> cases h
      · subst h1; simp [locAtoms, LocExpr.locs, aL, aL1, aL3] at he
      · subst h2; simp [locAtoms, LocExpr.locs, Loc.root, aL, aL3] at he
    · rintro ⟨R, F, π, hA, hF⟩
      simp only [AEnv.set, bootA, Function.update_apply] at hA
      split_ifs at hA <;> cases hA <;>
        simpa [aL, aL1, aL3] using (goodFam_all _ _ (by first
          | exact goodFam_fdu (goodFam_fdu (goodFam_fdu goodFam_const (.inr rfl)) (.inr rfl)) (.inl rfl)
          | exact goodFam_fdu (goodFam_fdu goodFam_const (.inr rfl)) (.inr rfl)
          | exact goodFam_const) hF)
    · rintro ⟨l, hl, he⟩
      simp [rootFamily] at hl
      rcases hl with ⟨⟨h1, -⟩, -⟩
      rcases h1 with h1 | h1 <;> (rw [h1.1] at he; simp [aL, aL1, aL3] at he)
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



/-! ### The run of Program 2: six steps, the last a D-Case -/

theorem ms_cons {DD : Decls} {FD : List FunDecl} {Θ Θ₁ Θ₂ : Theta} {S S₁ S₂ : Store}
    {M M₁ M₂ : MEnv} {e e₁ e₁' e₂ : Expr} (h : Nonempty (Step DD FD Θ S M e Θ₁ S₁ M₁ e₁))
    (he : e₁ = e₁') (r : MultiStep DD FD Θ₁ S₁ M₁ e₁' Θ₂ S₂ M₂ e₂) :
    MultiStep DD FD Θ S M e Θ₂ S₂ M₂ e₂ := by
  subst he; obtain ⟨h⟩ := h; exact .step _ _ _ _ _ _ _ _ _ _ _ _ h r

/-- `M0` with the fresh `F1^R ↦ tagNext(c₀)`. -/
def M1b : MEnv := Function.update M0 ⟨aF1, ρ0⟩ (some c0.tagNext)

def pats2v : List Pat :=
  [.mk kZ [] (.val (.locval (Loc.root aL rR))),
   .mk kS [(vz, ⟨tNat, ⟨aL3, ρ0⟩⟩)] (.val (.locval (Loc.root aL rR)))]

def S2b : Store := [] ++ [(⟨ρ0, 1⟩, kZ)]
def S3b : Store := S2b ++ [(⟨ρ0, 0⟩, kS)]

theorem isCursor1 : IsCursor decls tNat (.mk 1 fun _ => none) :=
  .mk _ _ _ (fun _ => tNat) (fun κ => by simpa using not_inFac κ) (by simp) (by simp)

/-- The traversal of the `Z` written at cell `R.ε[1]`. -/
noncomputable def vwfZ (S : Store) (hread : Holds S ρ0 1 kZ) :
    VWF decls S ρ0 (.mk 1 fun _ => none) tNat (.mk 2 fun _ => none) :=
  VWF.data ρ0 1 (fun _ => none) tNat kZ [] 0 0 (fun _ => .mk 1 fun _ => none)
    (fun j => j.elim0) (fun j => j.elim0) (fun _ => .mk 2 fun _ => none) isCursor1 hread inC_Z
    rfl rfl rfl (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) rfl (fun k => k.elim0)

theorem notin_M0_atoms {a : Atom} (ha : a ≠ aL) : a ∉ M0.atoms := by
  rintro ⟨l, hl, he⟩
  by_cases h : l = Loc.root aL rR
  · subst h; exact ha he.symm
  · simp [M0, Function.update_of_ne h] at hl

theorem notin_M1b_atoms {a : Atom} (ha : a ≠ aL) (ha' : a ≠ aF1) : a ∉ M1b.atoms := by
  rintro ⟨l, hl, he⟩
  by_cases h : l = ⟨aF1, ρ0⟩
  · subst h; exact ha' he.symm
  · simp only [M1b, Function.update_of_ne h] at hl; exact notin_M0_atoms ha ⟨l, hl, he⟩

/-- The final location map: `M1b` with the case binder's fresh `F2^R ↦ ⟨1⟩`. -/
def MFin2 : MEnv := Function.update M1b ⟨aF2, ρ0⟩ (some (.mk 1 fun _ => none))

/-- A step whose contractum is rewritten to an equal expression. -/
theorem step_eq {DD : Decls} {FD : List FunDecl} {Θ Θ₁ : Theta} {S S₁ : Store} {M M₁ : MEnv}
    {e e₁ e₁' : Expr} (h : Nonempty (Step DD FD Θ S M e Θ₁ S₁ M₁ e₁)) (he : e₁ = e₁') :
    Nonempty (Step DD FD Θ S M e Θ₁ S₁ M₁ e₁') := he ▸ h

/-! The six steps of `P2`'s run, each a theorem, so that a counted run can be assembled from them
(`SoCal.Examples.Legal.L03.run_steps`); `run2` chains them. -/

/-- After step 1 (D-LetLoc-Advance-Tags, fresh atom `F1`). -/
def e2_1 : Expr :=
  .letE vx ⟨tNat, Loc.root aF1 rR⟩ (.datacon kZ (Loc.root aF1 rR) [])
    (.letE vy ⟨tNat, Loc.root aL rR⟩ (.datacon kS (Loc.root aL rR) [.var vx]) (.case (.var vy) pats2))
/-- After step 2 (D-DataConstructor `Z` at `F1^R`). -/
def e2_2 : Expr :=
  .letE vx ⟨tNat, Loc.root aF1 rR⟩ (.val (.locval (Loc.root aF1 rR)))
    (.letE vy ⟨tNat, Loc.root aL rR⟩ (.datacon kS (Loc.root aL rR) [.var vx]) (.case (.var vy) pats2))
/-- After step 3 (D-Let-Val for `x`). -/
def e2_3 : Expr :=
  .letE vy ⟨tNat, Loc.root aL rR⟩ (.datacon kS (Loc.root aL rR) [.locval (Loc.root aF1 rR)])
    (.case (.var vy) pats2)
/-- After step 4 (D-DataConstructor `S` at `L^R`). -/
def e2_4 : Expr :=
  .letE vy ⟨tNat, Loc.root aL rR⟩ (.val (.locval (Loc.root aL rR))) (.case (.var vy) pats2)
/-- After step 5 (D-Let-Val for `y`). -/
def e2_5 : Expr := .case (.locval (Loc.root aL rR)) pats2v

/-- 1. D-LetLoc-Advance-Tags, fresh atom `F1`. -/
theorem run2_step1 : Nonempty (Step P2.decls P2.funs (programTheta P2 b1) [] M0 P2.main
    (programTheta P2 b1) [] M1b e2_1) := by
  rw [theta2]
  exact step_eq ⟨Step.ctx .hole _ _ _ main2 _ _ _ _
    (BStep.letLocTags (programTheta P1 b1) [] M0 aL1 aL ρ0 kS body2B aF1 c0
      ⟨[], [], tNat, tNat, c0, rfl, rfl, hΘ, .nil _, .nil _, rfl⟩
      ⟨notin_M0_atoms (by decide), by decide, by simp [funsAtoms]⟩ (by open_atom))⟩
    (by simp [e2_1, Ctx.fill, AtomRen.expr, body2B, pats2, Expr.mapLocs, Pat.listMapLocs, Pat.mapLocs,
      AtomRen.loc, Loc.mapAtom, Atom.rename, Loc.root, LTy.mapLoc, Val.mapLocs, aL, aL1, aF1, aL3])

/-- 2. D-DataConstructor `Z` at `F1^R`, under `let x`. -/
theorem run2_step2 : Nonempty (Step P2.decls P2.funs (programTheta P2 b1) [] M1b e2_1
    (programTheta P2 b1) S2b M1b e2_2) := by
  rw [theta2]
  exact ⟨Step.ctx (.letC vx ⟨tNat, Loc.root aF1 rR⟩ .hole _) _ _ _
    (.datacon kZ (Loc.root aF1 rR) []) _ _ _ _
    (BStep.dataCon (programTheta P1 b1) [] M1b kZ (Loc.root aF1 rR) [] 1 (fun _ => none)
      ⟨[], [], tNat, tNat, c0.tagNext, by simp [M1b, Loc.root, ρ0], rfl, hΘ, .nil _, .nil _, rfl⟩)⟩

/-- 3. D-Let-Val for `x`. -/
theorem run2_step3 : Nonempty (Step P2.decls P2.funs (programTheta P2 b1) S2b M1b e2_2
    (programTheta P2 b1) S2b M1b e2_3) := by
  rw [theta2]
  exact step_eq ⟨Step.ctx .hole _ _ _ _ _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))⟩
    (by simp [e2_3, Ctx.fill, Expr.subst1, Expr.substV, Val.substV, vecSubst, dropVars, rangeVars,
      Expr.freeVars, Val.vars, pats2, Pat.listFreeVars, Pat.freeVars, renameBinders, overlay,
      Pat.listSubstV, Pat.substV, vx, vy, vz])

/-- 4. D-DataConstructor `S` at `L^R`, under `let y`. -/
theorem run2_step4 : Nonempty (Step P2.decls P2.funs (programTheta P2 b1) S2b M1b e2_3
    (programTheta P2 b1) S3b M1b e2_4) := by
  rw [theta2]
  exact ⟨Step.ctx (.letC vy ⟨tNat, Loc.root aL rR⟩ .hole _) _ _ _
    (.datacon kS (Loc.root aL rR) [.locval (Loc.root aF1 rR)]) _ _ _ _
    (BStep.dataCon (programTheta P1 b1) S2b M1b kS (Loc.root aL rR) _ 0 (fun _ => none)
      ⟨[], [], tNat, tNat, c0, by simp [M1b, M0, Loc.root, ρ0, aL, aF1], rfl, hΘ, .nil _, .nil _,
        rfl⟩)⟩

/-- 5. D-Let-Val for `y`. -/
theorem run2_step5 : Nonempty (Step P2.decls P2.funs (programTheta P2 b1) S3b M1b e2_4
    (programTheta P2 b1) S3b M1b e2_5) := by
  rw [theta2]
  exact step_eq ⟨Step.ctx .hole _ _ _ _ _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))⟩
    (by simp [e2_5, Ctx.fill, Expr.subst1, Expr.substV, Val.substV, vecSubst, dropVars, rangeVars,
      Expr.freeVars, Val.vars, pats2, pats2v, renameBinders,
      overlay, Pat.listSubstV, Pat.substV, vy, vz, Loc.root, ρ0])

/-- 6. D-Case, clause `S`, fresh atom `F2`. -/
theorem run2_step6 : Nonempty (Step P2.decls P2.funs (programTheta P2 b1) S3b M1b e2_5
    (programTheta P2 b1) S3b MFin2 eFin) := by
  rw [theta2]
  refine step_eq ⟨Step.ctx .hole _ _ _ (.case (.locval (Loc.root aL rR)) pats2v) _ _ _ _
    (BStep.case (hwo := by decide) (hpos := by case_pos) (programTheta P1 b1) S3b M1b (Loc.root aL rR) pats2v 0 (fun _ => none) kS tNat
      [tNat] 1 [(vz, ⟨tNat, ⟨aL3, ρ0⟩⟩)] (.val (.locval (Loc.root aL rR))) 0 1
      (fun _ => .mk 0 fun _ => none) (fun j => j.elim0) (fun j => j.elim0)
      (fun k => .mk (k.1 + 1) fun _ => none) [aF2]
      ⟨[], [], tNat, tNat, c0, by simp [M1b, M0, Loc.root, ρ0, aL, aF1], rfl, hΘ, .nil _, .nil _,
        rfl⟩
      ⟨1, rfl⟩ inC_S rfl ?huniq rfl
      (fun h hh _ => by simp at hh; subst hh; rfl)
      nf_S.symm rfl rfl (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) rfl
      (fun k => match k with | ⟨0, _⟩ => vwfZ S3b ⟨0, rfl⟩)
      rfl (List.nodup_singleton _)
      (fun a ha => by
        simp at ha; subst ha
        exact ⟨notin_M1b_atoms (by decide) (by decide), by decide, by simp [funsAtoms]⟩) (by decide) (by decide) (by decide) (by decide) (by open_case))⟩ ?_
  case huniq =>
    intro κ' bs' e' h
    rcases κ' with _ | _ | κ'
    · simp [pats2v, kZ, kS] at h
    · rfl
    · simp [pats2v] at h
  · simp [Ctx.fill, eFin, Expr.substVec, Expr.substV, Expr.mapLocs, Val.mapLocs, Val.substV,
      Loc.mapAtom, Atom.renameVec, Loc.root, aL, aL3, aF2]

theorem run2 : MultiStep P2.decls P2.funs (programTheta P2 b1) [] M0 P2.main (programTheta P2 b1)
    S3b MFin2 eFin :=
  ms_cons run2_step1 rfl <| ms_cons run2_step2 rfl <| ms_cons run2_step3 rfl <|
    ms_cons run2_step4 rfl <| ms_cons run2_step5 rfl <| ms_cons run2_step6 rfl <| .refl _ _ _ _


/-- Non-vacuity with a `case`: every hypothesis of `thm_type_safety` holds for
`P2`, a concrete six-step run (the last step a D-Case) reaches `locval(L^R)`,
and there the configuration is well formed. Also `thm_progress` at `P2`'s
initial configuration. -/
theorem witness_nonvacuous_case :
    ConsistentAnnotations P2 b1 ∧ DeclaredAnnotations P2 b1 ∧
      SinglyBound P2.main P2.funs b1.L b1.R ∧
      (∃ (A' : AEnv) (N' U' : LocSet),
        Nonempty (ProgType (programTheta P2 b1) P2 b1.R b1.L A' N' U' ⟨tNat, Loc.root aL rR⟩)) ∧
      IsZeroCursor P2.decls b1.τ c0 ∧
      MultiStep P2.decls P2.funs (programTheta P2 b1) []
        (Function.update (fun _ => none) (Loc.root b1.L b1.R) (some c0)) P2.main
        (programTheta P2 b1) S3b MFin2 (.val (.locval (Loc.root aL rR))) ∧
      CfgWF P2.decls P2.funs (programTheta P2 b1) b1 S3b MFin2
        (.val (.locval (Loc.root aL rR))) tNat ∧
      CfgWF P2.decls P2.funs (programTheta P2 b1) b1 [] M0 P2.main tNat ∧
      (¬ P2.main.IsVal ∧ ∃ (Θ₁ : Theta) (S₁ : Store) (M₁ : MEnv) (e₁ : Expr),
        Theta.Ext (programTheta P2 b1) Θ₁ ∧
          Nonempty (Step P2.decls P2.funs (programTheta P2 b1) [] M0 P2.main Θ₁ S₁ M₁ e₁)) := by
  obtain ⟨A', N', U', ⟨Dp⟩⟩ := hprog2
  have hfin := thm_type_safety hcons2 hdecl2 hsb2 Dp hzero2 run2
  have hini := thm_type_safety hcons2 hdecl2 hsb2 Dp hzero2 (.refl _ _ _ _)
  have hnv : ¬ P2.main.IsVal := by simp [main2, Expr.IsVal]
  refine ⟨hcons2, hdecl2, hsb2, hprog2, hzero2, run2, hfin.2.1, hini.2.1, hnv, ?_⟩
  rcases thm_progress b1 hini.2.1 with h | h
  · exact absurd h hnv
  · exact h


/-! ### Program 3: a function call

```
f : ∀ M^R2. → Nat@M^R2 ;  f = Z M^R2 []
letloc L1^R = advanceTags L^R for S in
let x : Nat@L1^R = f [L1^R] in
S L^R [x]
```
(`f` = `vf`, the function `mkZ` of earlier listings.)
-/

@[simp] theorem P3_decls : P3.decls = decls := rfl
@[simp] theorem P3_funs : P3.funs = [fdZ] := rfl
@[simp] theorem P3_main : P3.main = main3 := rfl

theorem brel3_iff {R : Region} {τ : Ty} : BRel P3 b1 R τ ↔ (R = rR2 ∨ R = rR) ∧ τ = tNat := by
  simp [BRel, P3, main3, body3, fdZ, schemeZ, b1, Expr.letregions, Loc.root]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  · rintro ⟨rfl | rfl, rfl⟩ <;> simp

theorem hcons3 : ConsistentAnnotations P3 b1 := by
  intro R τ₁ τ₂ h₁ h₂
  rw [brel3_iff.1 h₁ |>.2, brel3_iff.1 h₂ |>.2]

theorem theta3_iff {R : Region} {τ : Ty} :
    programTheta P3 b1 R = some τ ↔ (R = rR2 ∨ R = rR) ∧ τ = tNat :=
  ⟨fun h => brel3_iff.1 (brel_of_programTheta h), fun h => programTheta_of hcons3 (brel3_iff.2 h)⟩

theorem hΘ3 : programTheta P3 b1 rR = some tNat := theta3_iff.2 ⟨.inr rfl, rfl⟩
theorem hΘ3' : programTheta P3 b1 rR2 = some tNat := theta3_iff.2 ⟨.inl rfl, rfl⟩

theorem regPath3_iff {R : Region} {π : Path} :
    RegPath decls (programTheta P3 b1) R π ↔ (R = rR2 ∨ R = rR) ∧ π = [] := by
  simp [RegPath, theta3_iff, pathOf_iff]

theorem inDesc3_iff {R : Region} {π π' : Path} :
    InDesc decls (programTheta P3 b1) R π π' ↔ (R = rR2 ∨ R = rR) ∧ π = [] ∧ π' = [] := by
  constructor
  · rintro ⟨τR, τp, πc, h1, h2, h3, rfl⟩
    obtain ⟨hR, rfl⟩ := theta3_iff.1 h1
    obtain ⟨rfl, rfl⟩ := typeAt_iff.1 h2
    obtain rfl := (pathOf_iff _).1 h3
    exact ⟨hR, rfl, rfl⟩
  · rintro ⟨hR, rfl, rfl⟩
    exact ⟨tNat, tNat, [], theta3_iff.2 ⟨hR, rfl⟩, .nil _, .nil _, rfl⟩

attribute [local simp] regPath3_iff inDesc3_iff theta3_iff hΘ3 hΘ3'

theorem hdecl3 : DeclaredAnnotations P3 b1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [P3, main3, body3, fdZ, Expr.letregions]
  · simp [P3, main3, body3, fdZ, Expr.starts, LocExpr.starts]
  · simp [P3, fdZ, schemeZ]; exact ⟨_, List.mem_singleton_self _, rfl⟩
  · exact ⟨_, List.mem_singleton_self _, rfl⟩

theorem hsb3 : SinglyBound P3.main P3.funs b1.L b1.R := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro ab hab
    simp [P3, main3, body3, Expr.atomBinders] at hab
    subst hab
    decide
  · intro rb hrb
    simp [P3, main3, body3, Expr.regionBinders] at hrb
  · intro i hi
    simp at hi; subst hi
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha; simp [FunDecl.boundAtoms, fdZ, schemeZ, Expr.atomBinders] at ha; subst ha
      exact ⟨by decide, fun j hj hne => absurd (by simpa using hj) hne⟩
    · intro r hr; simp [FunDecl.boundRegions, fdZ, schemeZ, Expr.regionBinders] at hr; subst hr
      exact ⟨by decide, fun j hj hne => absurd (by simpa using hj) hne⟩
    · intro ab hab; simp [fdZ, Expr.atomBinders] at hab
    · intro rb hrb; simp [fdZ, Expr.regionBinders] at hrb

theorem hzero3 : IsZeroCursor P3.decls b1.τ c0 := hzero

local macro "wsimp3" : tactic => `(tactic| simp [ρ0, Loc.root, rootFamily, bootA, constFam,
  famDescUpdate, AEnv.set, Function.update_apply, InFieldLinks, LocExpr.IsAdvField, aL, aL1,
  aL2, aL3, aM, rR, rR2, Loc.mk.injEq, Pos.mk.injEq, AtomFreshEnvs, TEnv.atoms, LocSet.atoms,
  CEnv.atoms, AEnv.atoms, locAtoms, LocExpr.locs, AObs, Pos.extend, fdZ, schemeZ] )

/-- `bootA` after the body's constructor write is `bootA` again. -/
theorem bootA_fdu :
    AEnv.set (bootA decls (programTheta P3 b1) rR2 aM) rR2
      (.started (famDescUpdate decls (programTheta P3 b1)
        (constFam decls (programTheta P3 b1) rR2 aM) rR2 [] aM)) =
    bootA decls (programTheta P3 b1) rR2 aM := by
  funext R
  by_cases h : R = rR2
  · subst h
    simp only [AEnv.set, Function.update_self, bootA, ite_true]
    congr 2
    funext π
    simp [famDescUpdate, constFam]
  · simp [AEnv.set, bootA, h]

/-- The body derivation, before `A'` is folded back to `bootA`. -/
noncomputable def bodyDeriv : Σ' (N' U' : LocSet), HasType P3.decls P3.funs (programTheta P3 b1)
    ⟨paramEnv fdZ.params fdZ.scheme.args,
      {l | ∃ q ∈ fdZ.scheme.quant.take fdZ.params.length, l = Loc.root q.1 q.2},
      fun _ => none,
      bootA P3.decls (programTheta P3 b1) fdZ.scheme.res.loc.pos.region fdZ.scheme.res.loc.atom,
      rootFamily P3.decls (programTheta P3 b1) fdZ.scheme.res.loc.atom fdZ.scheme.res.loc.pos.region,
      ∅,
      AEnv.set (bootA decls (programTheta P3 b1) rR2 aM) rR2
        (.started (famDescUpdate decls (programTheta P3 b1)
          (constFam decls (programTheta P3 b1) rR2 aM) rR2 [] aM)),
      N', U', fdZ.body, fdZ.scheme.res⟩ :=
  ⟨_, _, HasType.tData _ _ _ _ _ _ kZ aM ⟨rR2, []⟩ [] tNat tNat [] (fun _ => aM) (fun _ => aM)
    (constFam decls (programTheta P3 b1) rR2 aM)
    inC_Z hΘ3' (.nil _) rfl rfl
    (fun j h1 h2 => absurd h2 (by simp; omega))
    (fun h => absurd h (by simp))
    (fun k h1 h2 => absurd h2 (by simp; omega))
    (by simp [fdZ, schemeZ, Loc.root, rootFamily]) (by simp [InFieldLinks])
    (fun j h1 h2 => absurd h2 (by simp; omega))
    (fun π' h hne => absurd ((pathOf_iff _).1 h) hne)
    ⟨fun h => absurd h (by simp),
      fun _ => ⟨by wsimp3, by simp [fdZ, schemeZ, Loc.root, rootFamily]⟩⟩
    (fun j h1 h2 => absurd h2 (by simp; omega))
    (fun t ht => absurd ht (by simp))
    (by simp [fdZ, schemeZ, Loc.root, bootA])
    (fun j => absurd j.2 (by simp))
    (fun t => absurd t.2 (by simp))⟩

/-- Transport a derivation along an equation of its output allocation environment. -/
def castA' {DD : Decls} {FD : List FunDecl} {Θ : Theta} {Γ : TEnv} {Sg : LocSet} {C : CEnv}
    {A A₁ A₂ : AEnv} {N U N' U' : LocSet} {e : Expr} {t : LTy} (h : A₁ = A₂)
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A₁, N', U', e, t⟩) :
    HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A₂, N', U', e, t⟩ := h ▸ D

noncomputable def funOkZ : FunOk P3.decls P3.funs (programTheta P3 b1) fdZ :=
  FunOk.tFun fdZ bodyDeriv.1 bodyDeriv.2.1 ⟨rfl, rfl, fun i hi => absurd hi (by simp [fdZ]), fun _ => rfl⟩
    (by simp [fdZ, schemeZ]) List.nodup_nil
    (castA' bootA_fdu bodyDeriv.2.2)
    (by
      ext ⟨a, r, p⟩
      simp [bodyDeriv, fdZ, schemeZ, rootFamily, Loc.root])
    (by
      ext ⟨a, r, p⟩
      simp [bodyDeriv, fdZ, schemeZ, Loc.root])
    ⟨_, by first | exact hΘ0 | exact hΘ | exact hΘ1 | exact hΘ3 | exact hΘ3'⟩

/-! ### The T-Program derivation for Program 3 -/

theorem hprog3 : ∃ A' N' U', Nonempty
    (ProgType (programTheta P3 b1) P3 b1.R b1.L A' N' U' ⟨tNat, Loc.root aL rR⟩) := by
  refine ⟨_, _, _, ⟨ProgType.tProg _ _ _ _ tNat wfDecl (fun i => match i with | ⟨0, _⟩ => funOkZ | ⟨n + 1, h⟩ => absurd h (by simp)) (by simp [fdZ])
    ⟨by simp [fdZ, Expr.locvals], by simp [main3, body3, Expr.locvals, Val.locvals]⟩ hΘ3
    (HasType.tAdvTags (fun _ => none) ∅
      (Function.update (fun _ => none) (Loc.root aL rR) (some (.start rR tNat)))
      (bootA P3.decls (programTheta P3 b1) rR aL) (rootFamily P3.decls (programTheta P3 b1) aL rR) ∅
      _ _ _ aL1 aL aL ρ0 kS tNat tNat [tNat] (constFam P3.decls (programTheta P3 b1) rR aL) body3
      ⟨tNat, Loc.root aL rR⟩
      (by wsimp3) (by wsimp3) hΘ3 (.nil _) inC_S (by decide)
      ⟨rfl, by wsimp3, 0, fun _ => aL, rfl, rfl, fun i h1 h2 => absurd h2 (by omega)⟩
      ⟨by omega, rfl, fun _ => aL, rfl, rfl, fun k h1 h2 => absurd h2 (by simp; omega)⟩
      (fun κ π' h => absurd ((pathOf_iff _).1 h) (by simp))
      ?hfresh ?hN'' (by wsimp3) (by wsimp3)
      (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vx tNat (Loc.root aL1 rR) _ _ _
        (HasType.tApp _ _ _ _ _ _ vf schemeZ [] fdZ.body [Loc.root aL1 rR] [] (Loc.root aL1 rR) tNat
          ⟨fdZ, List.mem_singleton_self _, rfl, rfl, rfl, rfl, fun fd' h _ => List.mem_singleton.1 h⟩
          ⟨rfl, rfl, fun i hi => absurd hi (by simp), fun _ => rfl⟩ rfl
          (fun i κ hi hκ _ _ _ => by simp [schemeZ] at hi hκ; subst hi; subst hκ; rfl)
          rfl hΘ3 (.nil _) (by wsimp3) (by wsimp3) (by wsimp3)
          (fun πc h hne => absurd ((pathOf_iff _).1 h) hne)
          (fun πc h hne => absurd ((pathOf_iff _).1 h) hne)
          (fun πc h hne => absurd ((pathOf_iff _).1 h) hne)
          (fun i => absurd i.2 (by simp)))
        (HasType.tData _ _ _ _ _ _ kS aL ρ0 [.var vx] tNat tNat [tNat] (fun _ => aL) (fun _ => aL1)
          (famDescUpdate P3.decls (programTheta P3 b1)
            (constFam P3.decls (programTheta P3 b1) rR aL) rR [] aL1)
          inC_S hΘ3 (.nil _) rfl rfl
          (fun j h1 h2 => absurd h2 (by simp; omega))
          (fun _ => by wsimp3)
          (fun k h1 h2 => absurd h2 (by simp; omega))
          (by wsimp3) (by wsimp3)
          (fun j h1 h2 => absurd h2 (by simp; omega))
          (fun π' h hne => absurd ((pathOf_iff _).1 h) hne)
          ⟨fun _ => by wsimp3, fun h => absurd h (by simp)⟩
          (fun j h1 h2 => absurd h2 (by simp; omega))
          (fun t ht => by wsimp3)
          (by wsimp3)
          (fun j => absurd j.2 (by simp))
          (fun t => match t with
            | ⟨0, _⟩ => HasType.tVar _ _ _ _ _ _ vx tNat tNat (Loc.root aL1 rR) (by simp)
                  (by simp) hΘ3 (.nil _)
            | ⟨n + 1, h⟩ => absurd h (by simp)))))
    ?hdisch ?hroot⟩⟩
  case hN'' => wsimp3
  case hdisch => ext ⟨a, r, p⟩; wsimp3; intro h1 h2 h3; simp [h1, h2, h3]
  case hfresh =>
    refine ⟨by wsimp3, by wsimp3, by wsimp3, ?_, ?_, by wsimp3⟩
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
  case hroot => wsimp3



/-! ### The run of Program 3: five steps, one a D-App -/

/-! The five steps of `P3`'s run, each a theorem (`SoCal.Examples.Legal.L04.run_steps` counts
them); `run3` chains them. -/

/-- After step 1 (D-LetLoc-Advance-Tags, fresh atom `F1`). -/
def e3_1 : Expr :=
  .letE vx ⟨tNat, Loc.root aF1 rR⟩ (.app vf [Loc.root aF1 rR] []) (.datacon kS (Loc.root aL rR) [.var vx])
/-- After step 2 (D-App: `f [F1^R]`). -/
def e3_2 : Expr :=
  .letE vx ⟨tNat, Loc.root aF1 rR⟩ (.datacon kZ (Loc.root aF1 rR) []) (.datacon kS (Loc.root aL rR) [.var vx])
/-- After step 3 (D-DataConstructor `Z` at `F1^R`). -/
def e3_3 : Expr :=
  .letE vx ⟨tNat, Loc.root aF1 rR⟩ (.val (.locval (Loc.root aF1 rR))) (.datacon kS (Loc.root aL rR) [.var vx])
/-- After step 4 (D-Let-Val for `x`). -/
def e3_4 : Expr := .datacon kS (Loc.root aL rR) [.locval (Loc.root aF1 rR)]

/-- 1. D-LetLoc-Advance-Tags, fresh atom `F1`. -/
theorem run3_step1 : Nonempty (Step P3.decls P3.funs (programTheta P3 b1) [] M0 P3.main
    (programTheta P3 b1) [] M1b e3_1) :=
  step_eq ⟨Step.ctx .hole _ _ _ main3 _ _ _ _
    (BStep.letLocTags (programTheta P3 b1) [] M0 aL1 aL ρ0 kS body3 aF1 c0
      ⟨[], [], tNat, tNat, c0, rfl, rfl, hΘ3, .nil _, .nil _, rfl⟩
      ⟨notin_M0_atoms (by decide), by decide, by decide⟩ (by open_atom))⟩
    (by simp [e3_1, Ctx.fill, AtomRen.expr, body3, Expr.mapLocs, AtomRen.loc, Loc.mapAtom, Atom.rename,
      Loc.root, LTy.mapLoc, Val.mapLocs, aL, aL1, aF1])

/-- 2. D-App: `f [F1^R]`, under `let x`. -/
theorem run3_step2 : Nonempty (Step P3.decls P3.funs (programTheta P3 b1) [] M1b e3_1
    (programTheta P3 b1) [] M1b e3_2) :=
  step_eq ⟨Step.ctx (.letC vx ⟨tNat, Loc.root aF1 rR⟩ .hole _) _ _ _
    (.app vf [Loc.root aF1 rR] []) _ _ _ _
    (BStep.app (programTheta P3 b1) [] M1b vf [Loc.root aF1 rR] [] schemeZ [] fdZ.body
      (.datacon kZ (Loc.root aM rR2) []) ⟨[], [], []⟩ ⟨[], [], []⟩
      ⟨fdZ, List.mem_singleton_self _, rfl, rfl, rfl, rfl, fun fd' h _ => List.mem_singleton.1 h⟩
      ⟨rfl, rfl, fun i hi => absurd hi (by simp), fun _ => rfl⟩ rfl rfl
      (fun i κ hi hκ _ _ _ => by simp [schemeZ] at hi hκ; subst hi; subst hκ; rfl)
      ⟨List.nodup_nil, List.nodup_nil, List.nodup_nil, by simp, by simp, by simp⟩ rfl (by decide) (by decide) (by decide))⟩
    (by simp [e3_2, Ctx.fill, LocSubst.expr, Expr.mapLocs, LocSubst.loc, LocSubst.targetPos,
      LocSubst.pairs, LocSubst.atomMap, Pos.extend, schemeZ, Expr.substVec, Expr.substV,
      Loc.root, rR, rR2])

/-- 3. D-DataConstructor `Z` at `F1^R`, under `let x`. -/
theorem run3_step3 : Nonempty (Step P3.decls P3.funs (programTheta P3 b1) [] M1b e3_2
    (programTheta P3 b1) S2b M1b e3_3) :=
  ⟨Step.ctx (.letC vx ⟨tNat, Loc.root aF1 rR⟩ .hole _) _ _ _
    (.datacon kZ (Loc.root aF1 rR) []) _ _ _ _
    (BStep.dataCon (programTheta P3 b1) [] M1b kZ (Loc.root aF1 rR) [] 1 (fun _ => none)
      ⟨[], [], tNat, tNat, c0.tagNext, by simp [M1b, Loc.root, ρ0], rfl, hΘ3, .nil _, .nil _, rfl⟩)⟩

/-- 4. D-Let-Val for `x`. -/
theorem run3_step4 : Nonempty (Step P3.decls P3.funs (programTheta P3 b1) S2b M1b e3_3
    (programTheta P3 b1) S2b M1b e3_4) :=
  step_eq ⟨Step.ctx .hole _ _ _ _ _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))⟩
    (by simp [e3_4, Ctx.fill, Expr.subst1, Expr.substV, Val.substV, vecSubst])

/-- 5. D-DataConstructor `S` at `L^R`. -/
theorem run3_step5 : Nonempty (Step P3.decls P3.funs (programTheta P3 b1) S2b M1b e3_4
    (programTheta P3 b1) S3b M1b eFin) :=
  ⟨Step.ctx .hole _ _ _ e3_4 _ _ _ _
    (BStep.dataCon (programTheta P3 b1) S2b M1b kS (Loc.root aL rR) _ 0 (fun _ => none)
      ⟨[], [], tNat, tNat, c0, by simp [M1b, M0, Loc.root, ρ0, aL, aF1], rfl, hΘ3, .nil _, .nil _,
        rfl⟩)⟩

theorem run3 : MultiStep P3.decls P3.funs (programTheta P3 b1) [] M0 P3.main (programTheta P3 b1)
    S3b M1b eFin :=
  ms_cons run3_step1 rfl <| ms_cons run3_step2 rfl <| ms_cons run3_step3 rfl <|
    ms_cons run3_step4 rfl <| ms_cons run3_step5 rfl <| .refl _ _ _ _


/-- Non-vacuity with a function call: every hypothesis of `thm_type_safety`
holds for `P3` (one declaration, `FunOk` by T-FunctionDef), a concrete
five-step run (one step a D-App) reaches `locval(L^R)`, and there the
configuration is well formed; `thm_progress` at `P3`'s initial configuration. -/
theorem witness_nonvacuous_call :
    ConsistentAnnotations P3 b1 ∧ DeclaredAnnotations P3 b1 ∧
      SinglyBound P3.main P3.funs b1.L b1.R ∧
      (∃ (A' : AEnv) (N' U' : LocSet),
        Nonempty (ProgType (programTheta P3 b1) P3 b1.R b1.L A' N' U' ⟨tNat, Loc.root aL rR⟩)) ∧
      IsZeroCursor P3.decls b1.τ c0 ∧
      MultiStep P3.decls P3.funs (programTheta P3 b1) []
        (Function.update (fun _ => none) (Loc.root b1.L b1.R) (some c0)) P3.main
        (programTheta P3 b1) S3b M1b (.val (.locval (Loc.root aL rR))) ∧
      CfgWF P3.decls P3.funs (programTheta P3 b1) b1 S3b M1b
        (.val (.locval (Loc.root aL rR))) tNat ∧
      CfgWF P3.decls P3.funs (programTheta P3 b1) b1 [] M0 P3.main tNat ∧
      (¬ P3.main.IsVal ∧ ∃ (Θ₁ : Theta) (S₁ : Store) (M₁ : MEnv) (e₁ : Expr),
        Theta.Ext (programTheta P3 b1) Θ₁ ∧
          Nonempty (Step P3.decls P3.funs (programTheta P3 b1) [] M0 P3.main Θ₁ S₁ M₁ e₁)) := by
  obtain ⟨A', N', U', ⟨Dp⟩⟩ := hprog3
  have hfin := thm_type_safety hcons3 hdecl3 hsb3 Dp hzero3 run3
  have hini := thm_type_safety hcons3 hdecl3 hsb3 Dp hzero3 (.refl _ _ _ _)
  have hnv : ¬ P3.main.IsVal := by simp [main3, Expr.IsVal]
  refine ⟨hcons3, hdecl3, hsb3, hprog3, hzero3, run3, hfin.2.1, hini.2.1, hnv, ?_⟩
  rcases thm_progress b1 hini.2.1 with h | h
  · exact absurd h hnv
  · exact h


end SoCal.Witness
