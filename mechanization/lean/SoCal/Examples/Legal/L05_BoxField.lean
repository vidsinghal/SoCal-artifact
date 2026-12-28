/-
L05 (legal source program): one factored field.

Purpose. `Box` has one constructor with one field of another datatype, `P`, so
`MkBox`'s field is factored: it is stored in the region's field array at
`R.(MkBox,1)`, not beside the tag. The bootstrap pending family
`{L^{R.π} | π ∈ paths(Box)}` contains `L^{R.(MkBox,1)}`, where the payload is
written. An `advanceField` letloc then walks past the written payload (a
field chain of length one), and `MkBox` is written at `L^R`. It exercises
T-DataConstructor at a factored position (`m = 0, p = 0` for `MkP`) and at
`m = 1, p = 0` for `MkBox` (entry check through the field chain's last link),
T-LetLoc-Advance-Field with `j = 1`, and D-LetLoc-Advance-Field, whose premise
is a VWF traversal of the written `MkP`.

Listing: generated from `mechanization/examples/programs/L05.program.json` on
`mechanization/examples/legal/L05-box-field.md` (atoms `L` = `aL`, `L1` = `aL1`; region `R` = `rR`; variable `p` = `vp`). The program data (`decls`, `main`, `P`, `b`
and the symbols) is generated into `SoCal.Examples.Programs.L05`.

Classification: legal source program. Proved: `Admitted P b`; a four-step run
(D-DataConstructor, D-Let-Val, D-LetLoc-Advance-Field, D-DataConstructor) to
`locval(L^R)` with final store `[(R.(MkBox,1)[0], MkP), (R.ε[0], MkBox)]`; the
traversal of `Box` from the zero cursor over that store reads `MkBox` at
`R.ε[0]` and `MkP` at `R.(MkBox,1)[0]`; `thm_type_safety` at the initial and
final configurations.
-/
import SoCal.Examples.CommonSafety
import SoCal.Examples.ClaimShapes
import SoCal.Examples.Programs.L05

namespace SoCal.Examples.Legal.L05

open SoCal SoCal.Examples

def aF1 : Atom := ⟨2⟩

/-- The field key `(MkBox, 1)`. -/
def kB1 : Key := ⟨kMkBox, 1⟩
def ρ0 : Pos := ⟨rR, []⟩
/-- `R.(MkBox,1)`. -/
def ρB1 : Pos := ρ0.child kB1
/-- `L^{R.(MkBox,1)}`. -/
def lB1 : Loc := ⟨aL, ρB1⟩

@[simp] theorem P_decls : P.decls = decls := rfl
@[simp] theorem P_funs : P.funs = [] := rfl
@[simp] theorem P_main : P.main = main := rfl
@[simp] theorem b_R : b.R = rR := rfl
@[simp] theorem b_L : b.L = aL := rfl
@[simp] theorem b_τ : b.τ = tBox := rfl

/-! ### Datatype facts -/

theorem inCtors_iff (τ : Ty) (K : Con) (τs : List Ty) :
    InCtors decls τ K τs ↔ (τ = tP ∧ K = kMkP ∧ τs = []) ∨ (τ = tBox ∧ K = kMkBox ∧ τs = [tP]) := by
  simp only [InCtors, decls, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> simp_all
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> simp

theorem inC_MkP : InCtors decls tP kMkP [] := (inCtors_iff _ _ _).2 (.inl ⟨rfl, rfl, rfl⟩)
theorem inC_MkBox : InCtors decls tBox kMkBox [tP] := (inCtors_iff _ _ _).2 (.inr ⟨rfl, rfl, rfl⟩)

theorem inFac_iff (τ : Ty) (κ : Key) : InFac decls τ κ ↔ τ = tBox ∧ κ = kB1 := by
  constructor
  · rintro ⟨τs, τj, hK, h1, hj, hne⟩
    rw [inCtors_iff] at hK
    rcases hK with ⟨rfl, -, rfl⟩ | ⟨rfl, hK, rfl⟩
    · simp at hj
    · refine ⟨rfl, ?_⟩
      rcases κ with ⟨K, j⟩
      simp only at hK h1 hj; subst hK
      rcases j with _ | _ | j
      · omega
      · rfl
      · simp at hj
  · rintro ⟨rfl, rfl⟩
    exact ⟨[tP], tP, inC_MkBox, le_rfl, rfl, by decide⟩

theorem typeOfField_iff (K : Con) (j : ℕ) (τ' : Ty) :
    TypeOfField decls K j τ' ↔ K = kMkBox ∧ j = 1 ∧ τ' = tP := by
  constructor
  · rintro ⟨τ, τs, hK, -, h1, hj⟩
    rw [inCtors_iff] at hK
    rcases hK with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp at hj
    · rcases j with _ | _ | j
      · omega
      · simp at hj; exact ⟨rfl, rfl, hj.symm⟩
      · simp at hj
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨tBox, [tP], inC_MkBox, ?_, le_rfl, rfl⟩
    intro τ₂ τs₂ h
    rw [inCtors_iff] at h
    rcases h with ⟨-, h, -⟩ | ⟨rfl, -, rfl⟩
    · exact absurd h (by decide)
    · exact ⟨rfl, rfl⟩

theorem tof_B1 : TypeOfField decls kMkBox 1 tP := (typeOfField_iff _ _ _).2 ⟨rfl, rfl, rfl⟩

theorem pathOf_P (π : Path) : PathOf decls tP π ↔ π = [] := by
  constructor
  · rintro (_ | ⟨_, _, _, _, h, _, _⟩)
    · rfl
    · exact absurd ((inFac_iff _ _).1 h).1 (by decide)
  · rintro rfl; exact .nil _

theorem pathOf_iff (τ : Ty) (π : Path) : PathOf decls τ π ↔ π = [] ∨ (τ = tBox ∧ π = [kB1]) := by
  constructor
  · rintro (_ | ⟨_, τj, κ, π, h, hty, hp⟩)
    · exact .inl rfl
    · obtain ⟨rfl, rfl⟩ := (inFac_iff _ _).1 h
      obtain ⟨-, -, rfl⟩ := (typeOfField_iff _ _ _).1 hty
      obtain rfl := (pathOf_P _).1 hp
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

theorem wfDecl : WfDecl decls where
  names_unique := by decide
  complete := by
    intro d hd K τs hK τ' hτ'
    simp [decls] at hd
    rcases hd with rfl | rfl
    · simp at hK; obtain ⟨-, rfl⟩ := hK; simp at hτ'
    · simp at hK; obtain ⟨-, rfl⟩ := hK; simp at hτ'; subst hτ'; exact ⟨⟨tP, [(kMkP, [])]⟩, by simp [decls], rfl⟩
  ordered := by
    intro d hd K τs hK
    simp [decls] at hd
    rcases hd with rfl | rfl
    · simp at hK; obtain ⟨-, rfl⟩ := hK
      exact ⟨0, le_rfl, fun j hj => absurd hj (Nat.not_lt_zero _), fun j _ h => absurd h (by simp)⟩
    · simp at hK; obtain ⟨-, rfl⟩ := hK
      refine ⟨1, le_rfl, ?_, ?_⟩
      · intro j hj h; obtain rfl : j = 0 := by omega
        simp [tP, tBox]
      · intro j hj h; simp at h; omega
  acyclic := by
    intro τ h
    have hP : ∀ a c, Packs decls a c → a = tBox ∧ c = tP := by
      rintro a c ⟨K, τs, hK, hc, -⟩
      rw [inCtors_iff] at hK
      rcases hK with ⟨-, -, rfl⟩ | ⟨rfl, -, rfl⟩
      · simp at hc
      · simp at hc; exact ⟨rfl, hc⟩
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
    intro d hd; simp [decls] at hd; rcases hd with rfl | rfl <;> simp

@[simp] theorem tP_ne_tBox : tP ≠ tBox := by decide
@[simp] theorem tBox_ne_tP : tBox ≠ tP := by decide

@[simp] theorem nf_MkP : numFactored [] tP = 0 := rfl
@[simp] theorem nf_MkBox : numFactored [tP] tBox = 1 := by decide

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
  · exact ⟨⟨tBox, [(kMkBox, [tP])]⟩, by simp [P, decls], rfl⟩

theorem hsb : SinglyBound P.main P.funs b.L b.R := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro ab hab
    simp [P, main, Expr.atomBinders] at hab
    subst hab
    decide
  · intro rb hrb; simp [P, main, Expr.regionBinders] at hrb
  · intro i hi; simp [P] at hi

theorem hΘ : programTheta P b rR = some tBox := programTheta_boot hcons

theorem theta_iff {R : Region} {τ : Ty} : programTheta P b R = some τ ↔ R = rR ∧ τ = tBox := by
  constructor
  · intro h
    have := brel_of_programTheta h
    simpa [BRel, P, main, b, Expr.letregions] using this
  · rintro ⟨rfl, rfl⟩; exact hΘ

theorem regPath_iff {R : Region} {π : Path} :
    RegPath decls (programTheta P b) R π ↔ R = rR ∧ (π = [] ∨ π = [kB1]) := by
  simp [RegPath, theta_iff, pathOf_iff]

theorem inDesc_iff {R : Region} {π π' : Path} :
    InDesc decls (programTheta P b) R π π' ↔
      R = rR ∧ ((π = [] ∧ (π' = [] ∨ π' = [kB1])) ∨ (π = [kB1] ∧ π' = [kB1])) := by
  constructor
  · rintro ⟨τR, τp, πc, h1, h2, h3, rfl⟩
    obtain ⟨rfl, rfl⟩ := theta_iff.1 h1
    refine ⟨rfl, ?_⟩
    rcases (typeAt_iff _ _ _).1 h2 with ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · rcases (pathOf_iff _ _).1 h3 with rfl | ⟨-, rfl⟩ <;> simp
    · rcases (pathOf_iff _ _).1 h3 with rfl | ⟨h, -⟩
      · simp
      · exact absurd h (by decide)
  · rintro ⟨rfl, (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact ⟨tBox, tBox, [], hΘ, .nil _, .nil _, rfl⟩
    · exact ⟨tBox, tBox, [kB1], hΘ, .nil _, (pathOf_iff _ _).2 (.inr ⟨rfl, rfl⟩), rfl⟩
    · exact ⟨tBox, tP, [], hΘ, (typeAt_iff _ _ _).2 (.inr ⟨rfl, rfl, rfl⟩), .nil _, rfl⟩

theorem typeAt_B1 : TypeAt decls tBox [kB1] tP := (typeAt_iff _ _ _).2 (.inr ⟨rfl, rfl, rfl⟩)

/-! ### Cursors -/

/-- The empty cursor at index `i` (a cursor of `P`). -/
def cz (i : ℕ) : Cursor := .mk i fun _ => none

/-- The zero cursor of `Box`: `⟨0⟩` with `(MkBox,1) ↦ ⟨0⟩`. -/
def c0 : Cursor := .mk 0 (Function.update (fun _ => none) kB1 (some (cz 0)))

theorem isCursor_P (i : ℕ) : IsCursor decls tP (cz i) :=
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

theorem hzero : IsZeroCursor P.decls b.τ c0 := by
  refine .mk _ _ (fun _ => tP) (fun κ => ?_) (fun κ c' h => ?_) (fun κ c' h => ?_)
  · by_cases h : κ = kB1 <;> simp [h, inFac_iff]
  · by_cases h' : κ = kB1
    · subst h'; exact tof_B1
    · simp [h'] at h
  · by_cases h' : κ = kB1
    · subst h'; simp at h; subst h
      exact .mk _ _ (fun _ => tP) (fun κ => by simp [inFac_iff, tP, tBox]) (by simp) (by simp)
    · simp [h'] at h

/-! ### Freshness helpers -/

/-- Every atom a family holds lies in `S`. -/
def FamIn (S : Set Atom) (F : Path → Option Atom) : Prop := ∀ π a, F π = some a → a ∈ S

theorem famIn_const {S : Set Atom} {R : Region} {L : Atom} (h : L ∈ S) :
    FamIn S (constFam decls (programTheta P b) R L) := by
  intro π a hF; unfold constFam at hF; split_ifs at hF; cases hF; exact h

theorem famIn_desc {S : Set Atom} {F : Path → Option Atom} {R : Region} {π : Path} {L : Atom}
    (hF : FamIn S F) (h : L ∈ S) : FamIn S (famDescUpdate decls (programTheta P b) F R π L) := by
  intro π' a hF'; unfold famDescUpdate at hF'; split_ifs at hF'
  · cases hF'; exact h
  · exact hF _ _ hF'

theorem famIn_upd {S : Set Atom} {F : Path → Option Atom} {π : Path} {L : Atom}
    (hF : FamIn S F) (h : L ∈ S) : FamIn S (famUpdate F π L) := by
  intro π' a hF'; unfold famUpdate at hF'
  by_cases hπ : π' = π
  · subst hπ; simp at hF'; subst hF'; exact h
  · rw [Function.update_of_ne hπ] at hF'; exact hF _ _ hF'

theorem aenv_set_atoms {S : Set Atom} {A : AEnv} {R : Region} {F : Path → Option Atom} {a : Atom}
    (hA : a ∉ A.atoms) (hF : FamIn S F) (ha : a ∉ S) : a ∉ (A.set R (.started F)).atoms := by
  rintro ⟨R', F', π, hA', hF'⟩
  by_cases hR : R' = R
  · subst hR; simp [AEnv.set] at hA'; subst hA'; exact ha (hF _ _ hF')
  · rw [AEnv.set, Function.update_of_ne hR] at hA'; exact hA ⟨R', F', π, hA', hF'⟩

theorem bootA_atoms {a : Atom} (ha : a ≠ aL) : a ∉ (bootA decls (programTheta P b) rR aL).atoms := by
  rintro ⟨R', F', π, hA', hF'⟩
  unfold bootA at hA'; split_ifs at hA'; cases hA'
  exact ha (by simpa using famIn_const (S := {aL}) (R := rR) rfl _ _ hF')

/-! ### The T-Program derivation -/

local macro "wsimp" : tactic => `(tactic| simp [ρ0, ρB1, lB1, kB1, Pos.child, Pos.extend, Loc.root,
  rootFamily, bootA, constFam, famDescUpdate, famUpdate, AEnv.set, Function.update_apply,
  InFieldLinks, LocExpr.IsAdvField, aL, aL1, rR, kMkBox, kMkP, Loc.mk.injEq, Pos.mk.injEq,
  AtomFreshEnvs, TEnv.atoms, LocSet.atoms, CEnv.atoms, locAtoms, LocExpr.locs, AObs,
  regPath_iff, inDesc_iff, theta_iff, pathOf_iff, typeAt_iff, Key.mk.injEq])

attribute [local simp] hΘ

theorem hprog : ∃ A' N' U', Nonempty
    (ProgType (programTheta P b) P b.R b.L A' N' U' ⟨tBox, Loc.root aL rR⟩) := by
  refine ⟨_, _, _, ⟨ProgType.tProg _ _ _ _ tBox wfDecl (fun i => absurd i.2 (by simp))
    List.nodup_nil ⟨by simp, by simp [main, Expr.locvals, Val.locvals]⟩ hΘ
    (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vp tP lB1 _ _ _
      -- MkP at L^{R.(MkBox,1)}
      (HasType.tData _ _ _ _ _ _ kMkP aL ρB1 [] tP tBox [] (fun _ => aL) (fun _ => aL)
        (constFam P.decls (programTheta P b) rR aL)
        inC_MkP hΘ typeAt_B1 rfl rfl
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
      -- letloc L1^R = advanceField L^R (MkBox,1) beyond P@L^{R.(MkBox,1)}
      (HasType.tAdvField _ _ _ _ _ _ _ _ _ aL1 aL aL ρ0 kMkBox 1 tP _ _ _
        (by wsimp) (by wsimp) (by wsimp) (by wsimp) tof_B1
        ⟨le_rfl, rfl, fun _ => aL, rfl, rfl, fun k h1 h2 => absurd h2 (by omega)⟩
        ?hfresh ?hN'' (by wsimp) (Function.update_self _ _ _)
        -- MkBox at L^R
        (HasType.tData _ _ _ _ _ _ kMkBox aL ρ0 [.var vp] tBox tBox [tP]
          (fun j => if j = 0 then aL else aL1) (fun _ => aL1) _
          inC_MkBox hΘ (.nil _) rfl rfl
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
            | ⟨0, _⟩ => HasType.tVar _ _ _ _ _ _ vp tP tBox lB1 (by simp) (by simp)
                hΘ typeAt_B1)
          (fun t => absurd t.2 (by simp)))))
    ?hdisch ?hroot⟩⟩
  case hfresh =>
    refine ⟨by wsimp, by wsimp, by wsimp, ?_, ?_, by wsimp⟩
    · exact aenv_set_atoms (bootA_atoms (by decide)) (famIn_desc (famIn_const (S := {aL}) rfl) rfl) (by decide)
    · wsimp; intro x h1; simp [h1]
  case hN'' => wsimp; exact ⟨1, le_rfl, le_rfl, by decide⟩
  case hdisch => ext ⟨a, r, p⟩; wsimp; intro h1 h2 h3; subst h1 h2; rcases h3 with rfl | rfl <;> simp
  case hroot => wsimp

theorem typable : Typable P b := by
  obtain ⟨A', N', U', h⟩ := hprog
  exact ⟨A', N', U', _, h⟩

theorem admitted : Admitted P b := ⟨hcons, hdecl, hsb, typable⟩

/-! ### The run: four steps -/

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

/-- The initial location map `{L^R ↦ c₀}`. -/
def M0 : MEnv := initM b c0
/-- After D-LetLoc-Advance-Field with fresh atom `F1`:
`F1^R ↦ c₀[(MkBox,1) := ⟨1⟩]`. -/
def M1 : MEnv := Function.update M0 ⟨aF1, ρ0⟩ (some (c0.replace kB1 (cz 1)))

/-- After the payload write: `MkP` at `R.(MkBox,1)[0]`. -/
def S1 : Store := [(⟨ρB1, 0⟩, kMkP)]
/-- The final store. -/
def SFin : Store := [(⟨ρB1, 0⟩, kMkP), (⟨ρ0, 0⟩, kMkBox)]
def eFin : Expr := .val (.locval ⟨aL, ρ0⟩)

/-- The traversal of the written payload `MkP` at `R.(MkBox,1)`, from `⟨0⟩` to
`⟨1⟩`, over any store holding it at index 0. -/
def vwfP (S : Store) (h : Holds S ρB1 0 kMkP) : VWF decls S ρB1 (cz 0) tP (cz 1) :=
  VWF.data ρB1 0 (fun _ => none) tP kMkP [] 0 0 (fun _ => cz 0) (fun j => j.elim0)
    (fun j => j.elim0) (fun _ => cz 1) (isCursor_P 0) h inC_MkP rfl rfl rfl (fun j => j.elim0)
    (fun j => j.elim0) (fun j => j.elim0) rfl (fun k => k.elim0)

theorem proj_c0 : c0.proj [kB1] = some (cz 0) := by simp [c0, Cursor.proj]

theorem M0_root : M0 ⟨aL, ρ0⟩ = some c0 := by simp [M0, initM, Loc.root, ρ0]

theorem M1_root : M1 ⟨aL, ρ0⟩ = some c0 := by
  rw [M1, Function.update_of_ne (by simp [aL, aF1])]; exact M0_root

/-- The run, in exactly 4 steps. -/
theorem run_steps : SoCal.Exec.NSteps P.decls P.funs 4 (programTheta P b) [] (initM b c0) P.main
    (programTheta P b) SFin M1 eFin := by
  -- 1. D-DataConstructor `MkP` at `L^{R.(MkBox,1)}`, under `let p`
  refine ns_cons ⟨Step.ctx (.letC vp ⟨tP, lB1⟩ .hole _) _ _ _ (.datacon kMkP lB1 []) _ _ _ _
    (BStep.dataCon (programTheta P b) [] M0 kMkP lB1 [] 0 (fun _ => none)
      ⟨[], [kB1], tBox, tBox, c0, M0_root, rfl, hΘ, .nil _, (pathOf_iff _ _).2 (.inr ⟨rfl, rfl⟩),
        proj_c0⟩)⟩ rfl ?_
  -- 2. D-Let-Val for `p`
  refine ns_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))⟩
    (e₁' := .letloc ⟨aL1, ρ0⟩ (.advField ⟨aL, ρ0⟩ kMkBox 1 ⟨tP, ⟨aL, ρ0.child ⟨kMkBox, 1⟩⟩⟩)
      (.datacon kMkBox ⟨aL, ρ0⟩ [.locval lB1]))
    (by simp [Ctx.fill, Expr.subst1, Expr.substV, Val.substV, vecSubst, ρ0, Pos.child]) ?_
  -- 3. D-LetLoc-Advance-Field, fresh atom `F1`: traverse the written `MkP`
  refine ns_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _
    (BStep.letLocField (hwo := by decide) (programTheta P b) _ M0 aL1 aL aL ρ0 kMkBox 1 tP
      (.datacon kMkBox ⟨aL, ρ0⟩ [.locval lB1]) aF1 c0 (cz 0) (cz 1)
      ⟨[], [], tBox, tBox, c0, M0_root, rfl, hΘ, .nil _, .nil _, rfl⟩ proj_c0
      (vwfP _ ⟨0, rfl⟩) ?fresh1 (by open_atom))⟩
    (e₁' := .datacon kMkBox ⟨aL, ρ0⟩ [.locval lB1])
    (by simp [Ctx.fill, AtomRen.expr, Expr.mapLocs, AtomRen.loc, Loc.mapAtom, Atom.rename,
      Val.mapLocs, lB1, aL, aL1]) ?_
  case fresh1 =>
    refine ⟨?_, by decide, by simp [funsAtoms]⟩
    rintro ⟨l, hl, he⟩
    by_cases h : l = Loc.root aL rR
    · subst h; simp [Loc.root, aL, aF1] at he
    · simp [M0, initM, Function.update_of_ne h] at hl
  -- 4. D-DataConstructor `MkBox` at `L^R`
  refine ns_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _
    (BStep.dataCon (programTheta P b) _ M1 kMkBox ⟨aL, ρ0⟩
      [.locval lB1] 0 _ ⟨[], [], tBox, tBox, c0, M1_root, rfl, hΘ, .nil _, .nil _, rfl⟩)⟩
    rfl (.zero _ _ _ _)

theorem run : MultiStep P.decls P.funs (programTheta P b) [] (initM b c0) P.main
    (programTheta P b) SFin M1 eFin :=
  run_steps.multi

/-- The final store: `MkP` at `R.(MkBox,1)[0]`, then `MkBox` at `R.ε[0]`. -/
theorem final_store : SFin = [(⟨⟨rR, [⟨kMkBox, 1⟩]⟩, 0⟩, kMkP), (⟨⟨rR, []⟩, 0⟩, kMkBox)] := rfl

/-- The traversal of `Box` from the zero cursor at `R.ε` over the final store:
it reads `MkBox` at `R.ε[0]`, then the factored field's `MkP` at
`R.(MkBox,1)[0]`, and ends at `⟨1⟩` with `(MkBox,1) ↦ ⟨1⟩`. -/
def vwfResult : VWF decls SFin ρ0 c0 tBox (c0.replace kB1 (cz 1)).tagNext :=
  VWF.data ρ0 0 _ tBox kMkBox [tP] 1 0 (fun j => if j.1 = 0 then c0 else c0.replace kB1 (cz 1)) (fun _ => cz 0)
    (fun _ => cz 1) (fun _ => (c0.replace kB1 (cz 1)).tagNext) (isCursor_Box 0 _ (isCursor_P 0))
    ⟨1, rfl⟩ inC_MkBox (by simp) rfl rfl
    (fun j => match j with | ⟨0, _⟩ => proj_c0)
    (fun j => match j with | ⟨0, _⟩ => vwfP SFin ⟨0, rfl⟩)
    (fun j => match j with | ⟨0, _⟩ => rfl) rfl (fun k => k.elim0)

theorem result_reads : Nonempty (VWF decls SFin ρ0 c0 tBox (c0.replace kB1 (cz 1)).tagNext) :=
  ⟨vwfResult⟩

/-- The traversal reads exactly `R.ε[0]` (holding `MkBox`) and `R.(MkBox,1)[0]`
(holding `MkP`). -/
theorem result_tags : vwfResult.reads = {⟨ρ0, 0⟩, ⟨ρB1, 0⟩} ∧
    Holds SFin ρ0 0 kMkBox ∧ Holds SFin ρB1 0 kMkP := by
  refine ⟨?_, ⟨1, rfl⟩, ⟨0, rfl⟩⟩
  ext a
  simp only [vwfResult, vwfP, VWF.reads]
  simp [Fin.exists_fin_one]
  simp [VWF.reads]; rfl

/-! ### Type safety, instantiated -/

theorem safe_initial : CfgWF P.decls P.funs (programTheta P b) b [] (initM b c0) P.main tBox := by
  obtain ⟨A', N', U', ⟨Dp⟩⟩ := hprog
  exact (thm_type_safety hcons hdecl hsb Dp hzero (.refl _ _ _ _)).2.1

theorem safe_final : Theta.Ext (programTheta P b) (programTheta P b) ∧
    CfgWF P.decls P.funs (programTheta P b) b SFin M1 eFin tBox ∧ eFin.IsVal := by
  obtain ⟨A', N', U', ⟨Dp⟩⟩ := hprog
  have h := thm_type_safety hcons hdecl hsb Dp hzero run
  exact ⟨h.1, h.2.1, trivial⟩

/-! ### The catalog's claims

Each theorem below states one claim of `mechanization/examples/programs/L05.claims.json` in the
shape `SoCal.Examples.Claim` gives its kind; `SoCal.Examples.Programs.Claims` (generated) checks it
against the claims file. Admission is `admitted` itself. -/

section claims

open SoCal.Exec

/-- Claim `L05.execution`: the run `run_steps` reaches `locval(L^R)` in exactly 4 steps; its final
store `SFin` (`final_store`) has these events, all at `R`, writes no address twice, and reads `MkBox(MkP)`
(`vwfResult`): one final configuration. -/
theorem claim_execution : Claim.ExecStepsStore P b 4 2
    [(⟨⟨rR, [⟨kMkBox, 1⟩]⟩, 0⟩, kMkP), (⟨⟨rR, []⟩, 0⟩, kMkBox)]
    (.node kMkBox [.node kMkP []]) :=
  ⟨c0, hzero, _, _, _, run_steps, rfl, rfl, by decide, _, vwfResult, rfl⟩

/-- Claim `L05.type-safety`: `thm_type_safety` from the initial configuration (`safe_initial`
and `safe_final` are its instances at the first and last configurations of `run`). -/
theorem claim_type_safety : Claim.TypeSafety P b := Claim.TypeSafety.of_admitted admitted hzero

end claims

end SoCal.Examples.Legal.L05
