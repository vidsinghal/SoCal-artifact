/-
L06 (legal source program): two factored fields, a field chain of length 2.

Purpose. `Pair` has one constructor with two fields of another datatype, `P`,
so both fields are factored, each into its own field array (`R.(MkPair,1)` and
`R.(MkPair,2)`). Both payloads are written at the bootstrap family's members
`L^{R.(MkPair,1)}` and `L^{R.(MkPair,2)}`; two `advanceField` letlocs then
build the field chain `L^R ↣ L1^R ↣ L2^R`, and `MkPair` is written at `L^R`.
It exercises T-LetLoc-Advance-Field at `j = 1` and at `j = 2` (FieldChain with
one link, whose recorded located type must be `P@L^{R.(MkPair,1)}`), and
T-DataConstructor at `m = 2, p = 0` (both chain entries in `C`, both chain
locations pending, entry check at the chain's last link `L2`). The run takes
two D-LetLoc-Advance-Field steps, each with a VWF traversal of one written
payload, the second from the cursor the first produced.

Listing: generated from `mechanization/examples/programs/L06.program.json` on
`mechanization/examples/legal/L06-pair-fields.md` (atoms `L` = `aL`, `L1` = `aL1`, `L2` = `aL2`; region `R` = `rR`; variables `p1` = `vp1`, `p2` = `vp2`). The program data (`decls`, `main`, `P`, `b`
and the symbols) is generated into `SoCal.Examples.Programs.L06`.

Classification: legal source program. Proved: `Admitted P b`; a seven-step run
to `locval(L^R)` with final store
`[(R.(MkPair,1)[0], MkP), (R.(MkPair,2)[0], MkP), (R.ε[0], MkPair)]`; the
traversal of `Pair` from the zero cursor over that store reads the three cells
back; `thm_type_safety` at the initial and final configurations.
-/
import SoCal.Examples.CommonSafety
import SoCal.Examples.ClaimShapes
import SoCal.Examples.Programs.L06

namespace SoCal.Examples.Legal.L06

open SoCal SoCal.Examples

def aF1 : Atom := ⟨3⟩
def aF2 : Atom := ⟨4⟩

def k1 : Key := ⟨kMkPair, 1⟩
def k2 : Key := ⟨kMkPair, 2⟩
def ρ0 : Pos := ⟨rR, []⟩
/-- `R.(MkPair,1)` and `R.(MkPair,2)`. -/
def ρ1 : Pos := ρ0.child k1
def ρ2 : Pos := ρ0.child k2
def l1 : Loc := ⟨aL, ρ1⟩
def l2 : Loc := ⟨aL, ρ2⟩

@[simp] theorem P_decls : P.decls = decls := rfl
@[simp] theorem P_funs : P.funs = [] := rfl
@[simp] theorem P_main : P.main = main := rfl
@[simp] theorem b_R : b.R = rR := rfl
@[simp] theorem b_L : b.L = aL := rfl
@[simp] theorem b_τ : b.τ = tPair := rfl

@[simp] theorem tP_ne_tPair : tP ≠ tPair := by decide
@[simp] theorem tPair_ne_tP : tPair ≠ tP := by decide
@[simp] theorem k1_ne_k2 : k1 ≠ k2 := by decide
@[simp] theorem k2_ne_k1 : k2 ≠ k1 := by decide

/-! ### Datatype facts -/

theorem inCtors_iff (τ : Ty) (K : Con) (τs : List Ty) :
    InCtors decls τ K τs ↔
      (τ = tP ∧ K = kMkP ∧ τs = []) ∨ (τ = tPair ∧ K = kMkPair ∧ τs = [tP, tP]) := by
  simp only [InCtors, decls, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> simp_all
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> simp

theorem inC_MkP : InCtors decls tP kMkP [] := (inCtors_iff _ _ _).2 (.inl ⟨rfl, rfl, rfl⟩)
theorem inC_MkPair : InCtors decls tPair kMkPair [tP, tP] :=
  (inCtors_iff _ _ _).2 (.inr ⟨rfl, rfl, rfl⟩)

theorem inFac_iff (τ : Ty) (κ : Key) : InFac decls τ κ ↔ τ = tPair ∧ (κ = k1 ∨ κ = k2) := by
  constructor
  · rintro ⟨τs, τj, hK, h1, hj, hne⟩
    rw [inCtors_iff] at hK
    rcases hK with ⟨rfl, -, rfl⟩ | ⟨rfl, hK, rfl⟩
    · simp at hj
    · refine ⟨rfl, ?_⟩
      rcases κ with ⟨K, j⟩
      simp only at hK h1 hj; subst hK
      rcases j with _ | _ | _ | j
      · omega
      · exact .inl rfl
      · exact .inr rfl
      · simp at hj
  · rintro ⟨rfl, rfl | rfl⟩
    · exact ⟨[tP, tP], tP, inC_MkPair, le_rfl, rfl, by decide⟩
    · exact ⟨[tP, tP], tP, inC_MkPair, by decide, rfl, by decide⟩

theorem typeOfField_iff (K : Con) (j : ℕ) (τ' : Ty) :
    TypeOfField decls K j τ' ↔ K = kMkPair ∧ (j = 1 ∨ j = 2) ∧ τ' = tP := by
  constructor
  · rintro ⟨τ, τs, hK, -, h1, hj⟩
    rw [inCtors_iff] at hK
    rcases hK with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp at hj
    · rcases j with _ | _ | _ | j
      · omega
      · simp at hj; exact ⟨rfl, .inl rfl, hj.symm⟩
      · simp at hj; exact ⟨rfl, .inr rfl, hj.symm⟩
      · simp at hj
  · rintro ⟨rfl, hj, rfl⟩
    refine ⟨tPair, [tP, tP], inC_MkPair, ?_, by omega, by rcases hj with rfl | rfl <;> rfl⟩
    intro τ₂ τs₂ h
    rw [inCtors_iff] at h
    rcases h with ⟨-, h, -⟩ | ⟨rfl, -, rfl⟩
    · exact absurd h (by decide)
    · exact ⟨rfl, rfl⟩

theorem tof_1 : TypeOfField decls kMkPair 1 tP := (typeOfField_iff _ _ _).2 ⟨rfl, .inl rfl, rfl⟩
theorem tof_2 : TypeOfField decls kMkPair 2 tP := (typeOfField_iff _ _ _).2 ⟨rfl, .inr rfl, rfl⟩

theorem pathOf_P (π : Path) : PathOf decls tP π ↔ π = [] := by
  constructor
  · rintro (_ | ⟨_, _, _, _, h, _, _⟩)
    · rfl
    · exact absurd ((inFac_iff _ _).1 h).1 (by decide)
  · rintro rfl; exact .nil _

theorem pathOf_iff (τ : Ty) (π : Path) :
    PathOf decls τ π ↔ π = [] ∨ (τ = tPair ∧ (π = [k1] ∨ π = [k2])) := by
  constructor
  · rintro (_ | ⟨_, τj, κ, π, h, hty, hp⟩)
    · exact .inl rfl
    · obtain ⟨rfl, hκ⟩ := (inFac_iff _ _).1 h
      obtain ⟨-, -, rfl⟩ := (typeOfField_iff _ _ _).1 hty
      obtain rfl := (pathOf_P _).1 hp
      exact .inr ⟨rfl, by rcases hκ with rfl | rfl <;> simp⟩
  · rintro (rfl | ⟨rfl, rfl | rfl⟩)
    · exact .nil _
    · exact .cons _ _ _ _ ((inFac_iff _ _).2 ⟨rfl, .inl rfl⟩) tof_1 (.nil _)
    · exact .cons _ _ _ _ ((inFac_iff _ _).2 ⟨rfl, .inr rfl⟩) tof_2 (.nil _)

theorem typeAt_iff (τ : Ty) (π : Path) (τ' : Ty) :
    TypeAt decls τ π τ' ↔ (π = [] ∧ τ' = τ) ∨ (τ = tPair ∧ (π = [k1] ∨ π = [k2]) ∧ τ' = tP) := by
  constructor
  · rintro (_ | ⟨_, τj, _, κ, π, h, hty, hp⟩)
    · exact .inl ⟨rfl, rfl⟩
    · obtain ⟨rfl, hκ⟩ := (inFac_iff _ _).1 h
      obtain ⟨-, -, rfl⟩ := (typeOfField_iff _ _ _).1 hty
      rcases hp with _ | ⟨_, _, _, _, _, h', _, _⟩
      · exact .inr ⟨rfl, by rcases hκ with rfl | rfl <;> simp, rfl⟩
      · exact absurd ((inFac_iff _ _).1 h').1 (by decide)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl, rfl⟩)
    · exact .nil _
    · exact .cons _ _ _ _ _ ((inFac_iff _ _).2 ⟨rfl, .inl rfl⟩) tof_1 (.nil _)
    · exact .cons _ _ _ _ _ ((inFac_iff _ _).2 ⟨rfl, .inr rfl⟩) tof_2 (.nil _)

theorem wfDecl : WfDecl decls where
  names_unique := by decide
  complete := by
    intro d hd K τs hK τ' hτ'
    simp [decls] at hd
    rcases hd with rfl | rfl
    · simp at hK; obtain ⟨-, rfl⟩ := hK; simp at hτ'
    · simp at hK; obtain ⟨-, rfl⟩ := hK; simp at hτ'; subst hτ'
      exact ⟨⟨tP, [(kMkP, [])]⟩, by simp [decls], rfl⟩
  ordered := by
    intro d hd K τs hK
    simp [decls] at hd
    rcases hd with rfl | rfl
    · simp at hK; obtain ⟨-, rfl⟩ := hK
      exact ⟨0, le_rfl, fun j hj => absurd hj (Nat.not_lt_zero _), fun j _ h => absurd h (by simp)⟩
    · simp at hK; obtain ⟨-, rfl⟩ := hK
      refine ⟨2, le_rfl, ?_, ?_⟩
      · intro j hj h
        rcases j with _ | _ | j
        · simp [tP, tPair]
        · simp [tP, tPair]
        · omega
      · intro j hj h; simp at h; omega
  acyclic := by
    intro τ h
    have hP : ∀ a c, Packs decls a c → a = tPair ∧ c = tP := by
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
    have hP'' : ∀ a c, Relation.TransGen (Packs decls) a c → a = tPair := by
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

@[simp] theorem nf_MkP : numFactored [] tP = 0 := rfl
@[simp] theorem nf_MkPair : numFactored [tP, tP] tPair = 2 := by decide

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
  · exact ⟨⟨tPair, [(kMkPair, [tP, tP])]⟩, by simp [P, decls], rfl⟩

theorem hsb : SinglyBound P.main P.funs b.L b.R := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro ab hab
    simp [P, main, Expr.atomBinders] at hab
    rcases hab with rfl | rfl <;> decide
  · intro rb hrb; simp [P, main, Expr.regionBinders] at hrb
  · intro i hi; simp [P] at hi

theorem hΘ : programTheta P b rR = some tPair := programTheta_boot hcons

theorem theta_iff {R : Region} {τ : Ty} : programTheta P b R = some τ ↔ R = rR ∧ τ = tPair := by
  constructor
  · intro h
    have := brel_of_programTheta h
    simpa [BRel, P, main, b, Expr.letregions] using this
  · rintro ⟨rfl, rfl⟩; exact hΘ

theorem regPath_iff {R : Region} {π : Path} :
    RegPath decls (programTheta P b) R π ↔ R = rR ∧ (π = [] ∨ π = [k1] ∨ π = [k2]) := by
  simp [RegPath, theta_iff, pathOf_iff]

theorem inDesc_iff {R : Region} {π π' : Path} :
    InDesc decls (programTheta P b) R π π' ↔
      R = rR ∧ ((π = [] ∧ (π' = [] ∨ π' = [k1] ∨ π' = [k2])) ∨
        (π = [k1] ∧ π' = [k1]) ∨ (π = [k2] ∧ π' = [k2])) := by
  constructor
  · rintro ⟨τR, τp, πc, h1, h2, h3, rfl⟩
    obtain ⟨rfl, rfl⟩ := theta_iff.1 h1
    refine ⟨rfl, ?_⟩
    rcases (typeAt_iff _ _ _).1 h2 with ⟨rfl, rfl⟩ | ⟨-, rfl | rfl, rfl⟩
    · rcases (pathOf_iff _ _).1 h3 with rfl | ⟨-, rfl | rfl⟩ <;> simp
    · rcases (pathOf_iff _ _).1 h3 with rfl | ⟨h, -⟩
      · simp
      · exact absurd h (by decide)
    · rcases (pathOf_iff _ _).1 h3 with rfl | ⟨h, -⟩
      · simp
      · exact absurd h (by decide)
  · rintro ⟨rfl, (⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact ⟨tPair, tPair, [], hΘ, .nil _, .nil _, rfl⟩
    · exact ⟨tPair, tPair, [k1], hΘ, .nil _, (pathOf_iff _ _).2 (.inr ⟨rfl, .inl rfl⟩), rfl⟩
    · exact ⟨tPair, tPair, [k2], hΘ, .nil _, (pathOf_iff _ _).2 (.inr ⟨rfl, .inr rfl⟩), rfl⟩
    · exact ⟨tPair, tP, [], hΘ, (typeAt_iff _ _ _).2 (.inr ⟨rfl, .inl rfl, rfl⟩), .nil _, rfl⟩
    · exact ⟨tPair, tP, [], hΘ, (typeAt_iff _ _ _).2 (.inr ⟨rfl, .inr rfl, rfl⟩), .nil _, rfl⟩

theorem typeAt_1 : TypeAt decls tPair [k1] tP := (typeAt_iff _ _ _).2 (.inr ⟨rfl, .inl rfl, rfl⟩)
theorem typeAt_2 : TypeAt decls tPair [k2] tP := (typeAt_iff _ _ _).2 (.inr ⟨rfl, .inr rfl, rfl⟩)

/-! ### Cursors -/

/-- The empty cursor at index `i` (a cursor of `P`). -/
def cz (i : ℕ) : Cursor := .mk i fun _ => none

/-- A cursor of `Pair`: root index `i`, sub-cursors `a` at `(MkPair,1)` and `c`
at `(MkPair,2)`. -/
def cPair (i : ℕ) (a c : Cursor) : Cursor :=
  .mk i fun κ => if κ = k1 then some a else if κ = k2 then some c else none

/-- The zero cursor of `Pair`. -/
def c0 : Cursor := cPair 0 (cz 0) (cz 0)

theorem isCursor_P (i : ℕ) : IsCursor decls tP (cz i) :=
  .mk _ _ _ (fun _ => tP) (fun κ => by simp [inFac_iff]) (by simp) (by simp)

theorem isCursor_Pair (i : ℕ) (a c : Cursor) (ha : IsCursor decls tP a) (hc : IsCursor decls tP c) :
    IsCursor decls tPair (cPair i a c) := by
  refine .mk _ _ _ (fun _ => tP) (fun κ => ?_) (fun κ c' h => ?_) (fun κ c' h => ?_)
  · by_cases h1 : κ = k1
    · subst h1; simp [inFac_iff]
    · by_cases h2 : κ = k2
      · subst h2; simp [inFac_iff]
      · simp [h1, h2, inFac_iff]
  · by_cases h1 : κ = k1
    · subst h1; exact tof_1
    · by_cases h2 : κ = k2
      · subst h2; exact tof_2
      · simp [h1, h2] at h
  · by_cases h1 : κ = k1
    · subst h1; simp at h; subst h; exact ha
    · by_cases h2 : κ = k2
      · subst h2; simp at h; subst h; exact hc
      · simp [h1, h2] at h

theorem hzero : IsZeroCursor P.decls b.τ c0 := by
  have hz : IsZeroCursor decls tP (cz 0) :=
    .mk _ _ (fun _ => tP) (fun κ => by simp [inFac_iff]) (by simp) (by simp)
  refine .mk _ _ (fun _ => tP) (fun κ => ?_) (fun κ c' h => ?_) (fun κ c' h => ?_)
  · by_cases h1 : κ = k1
    · subst h1; simp [inFac_iff]
    · by_cases h2 : κ = k2
      · subst h2; simp [inFac_iff]
      · simp [h1, h2, inFac_iff]
  · by_cases h1 : κ = k1
    · subst h1; exact tof_1
    · by_cases h2 : κ = k2
      · subst h2; exact tof_2
      · simp [h1, h2] at h
  · by_cases h1 : κ = k1
    · subst h1; simp at h; subst h; exact hz
    · by_cases h2 : κ = k2
      · subst h2; simp at h; subst h; exact hz
      · simp [h1, h2] at h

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

/-- The chain atoms `L₀ = L, L₁ = L1, L₂ = L2`. -/
def chain (j : ℕ) : Atom := if j = 0 then aL else if j = 1 then aL1 else aL2

local macro "wsimp" : tactic => `(tactic| simp [ρ0, ρ1, ρ2, l1, l2, k1, k2, Pos.child, Pos.extend,
  Loc.root, rootFamily, bootA, constFam, famDescUpdate, famUpdate, AEnv.set, Function.update_apply,
  InFieldLinks, LocExpr.IsAdvField, aL, aL1, aL2, rR, kMkPair, kMkP, Loc.mk.injEq, Pos.mk.injEq,
  AtomFreshEnvs, TEnv.atoms, LocSet.atoms, CEnv.atoms, locAtoms, LocExpr.locs, AObs,
  regPath_iff, inDesc_iff, theta_iff, pathOf_iff, typeAt_iff, Key.mk.injEq, vp1, vp2, chain])

attribute [local simp] hΘ

theorem hprog : ∃ A' N' U', Nonempty
    (ProgType (programTheta P b) P b.R b.L A' N' U' ⟨tPair, Loc.root aL rR⟩) := by
  refine ⟨_, _, _, ⟨ProgType.tProg _ _ _ _ tPair wfDecl (fun i => absurd i.2 (by simp))
    List.nodup_nil ⟨by simp, by simp [main, Expr.locvals, Val.locvals]⟩ hΘ
    (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vp1 tP l1 _ _ _
      -- MkP at L^{R.(MkPair,1)}
      (HasType.tData _ _ _ _ _ _ kMkP aL ρ1 [] tP tPair [] (fun _ => aL) (fun _ => aL)
        (constFam P.decls (programTheta P b) rR aL)
        inC_MkP hΘ typeAt_1 rfl rfl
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
    (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vp2 tP l2 _ _ _
      -- MkP at L^{R.(MkPair,2)}
      (HasType.tData _ _ _ _ _ _ kMkP aL ρ2 [] tP tPair [] (fun _ => aL) (fun _ => aL) _
        inC_MkP hΘ typeAt_2 rfl rfl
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
        (Function.update_self _ _ _)
        (fun j => absurd j.2 (by simp))
        (fun t => absurd t.2 (by simp)))
      -- letloc L1^R = advanceField L^R (MkPair,1) beyond P@L^{R.(MkPair,1)}
      (HasType.tAdvField _ _ _ _ _ _ _ _ _ aL1 aL aL ρ0 kMkPair 1 tP _ _ _
        (by wsimp) (by wsimp) (by wsimp) (by wsimp) tof_1
        ⟨le_rfl, rfl, fun _ => aL, rfl, rfl, fun k h1 h2 => absurd h2 (by omega)⟩
        ?hfresh1 ?hN1 (by wsimp) (Function.update_self _ _ _)
      -- letloc L2^R = advanceField L1^R (MkPair,2) beyond P@L^{R.(MkPair,2)}
      (HasType.tAdvField _ _ _ _ _ _ _ _ _ aL2 aL1 aL ρ0 kMkPair 2 tP _ _ _
        (by wsimp) (by wsimp) (by wsimp) (by wsimp) tof_2
        ⟨by omega, rfl, chain, rfl, rfl, fun k h1 h2 => by
          obtain rfl : k = 1 := by omega
          exact ⟨tP, tof_1, by wsimp⟩⟩
        ?hfresh2 ?hN2 (by wsimp) (Function.update_self _ _ _)
        -- MkPair at L^R
        (HasType.tData _ _ _ _ _ _ kMkPair aL ρ0 [.var vp1, .var vp2] tPair tPair [tP, tP]
          chain (fun _ => aL2) _
          inC_MkPair hΘ (.nil _) rfl rfl
          (fun j h1 h2 τj hτj => by
            simp at h2
            rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl <;>
              (simp at hτj; subst hτj; wsimp))
          (fun h => absurd h (by simp))
          (fun k h1 h2 => absurd h2 (by simp; omega))
          (by wsimp) (by wsimp)
          (fun j h1 h2 => by
            simp at h2
            rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl <;> wsimp)
          (fun π' h hne Lx hLx => by
            rcases (pathOf_iff _ _).1 h with h | ⟨-, rfl | rfl⟩
            · exact absurd h hne
            · exfalso; revert hLx; wsimp
            · exfalso; revert hLx; wsimp)
          ⟨fun h => absurd h (by simp), fun _ => ⟨by wsimp, by wsimp⟩⟩
          (fun j h1 h2 => by
            simp at h2
            rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl <;> wsimp)
          (fun t ht => absurd ht (by simp))
          (Function.update_self _ _ _)
          (fun j => match j with
            | ⟨0, _⟩ => HasType.tVar _ _ _ _ _ _ vp1 tP tPair l1 (by wsimp) (by wsimp)
                hΘ typeAt_1
            | ⟨1, _⟩ => HasType.tVar _ _ _ _ _ _ vp2 tP tPair l2 (by wsimp) (by wsimp)
                hΘ typeAt_2)
          (fun t => absurd t.2 (by simp)))))))
    ?hdisch ?hroot⟩⟩
  case hfresh1 =>
    refine ⟨?_, by wsimp, ?_, ?_, ?_, by wsimp⟩
    · rintro ⟨x, t, h, he⟩
      simp only [Function.update_apply] at h
      split_ifs at h <;> cases h <;> simp [l1, l2, aL, aL1] at he
    · rintro ⟨l, le, h, he⟩
      simp only [Function.update_apply] at h
      split_ifs at h with h1
      cases h
      · subst h1; simp [Loc.root, locAtoms, LocExpr.locs, aL, aL1] at he
    · exact aenv_set_atoms (S := {aL}) (aenv_set_atoms (S := {aL}) (bootA_atoms (by decide))
        (famIn_desc (famIn_const rfl) rfl) (by simp [aL, aL1]))
        (famIn_desc (famIn_desc (famIn_const rfl) rfl) rfl) (by simp [aL, aL1])
    · wsimp; intro x h1; simp [h1]
  case hN1 => wsimp; exact ⟨1, le_rfl, by decide, by decide⟩
  case hfresh2 =>
    refine ⟨?_, by wsimp, ?_, ?_, ?_, by wsimp⟩
    · rintro ⟨x, t, h, he⟩
      simp only [Function.update_apply] at h
      split_ifs at h <;> cases h <;> simp [l1, l2, aL, aL2] at he
    · rintro ⟨l, le, h, he⟩
      simp only [Function.update_apply] at h
      split_ifs at h with h1 h2 <;> cases h
      · subst h1; simp [locAtoms, LocExpr.locs, aL, aL1, aL2] at he
      · subst h2; simp [Loc.root, locAtoms, LocExpr.locs, aL, aL2] at he
    · exact aenv_set_atoms (S := {aL, aL1}) (aenv_set_atoms (S := {aL}) (aenv_set_atoms (S := {aL})
        (bootA_atoms (by decide))
        (famIn_desc (famIn_const rfl) rfl) (by simp [aL, aL2]))
        (famIn_desc (famIn_desc (famIn_const rfl) rfl) rfl) (by simp [aL, aL2]))
        (famIn_upd (famIn_desc (famIn_desc (famIn_const (by simp)) (by simp)) (by simp)) (by simp))
        (by simp [aL, aL1, aL2])
    · wsimp; intro x h1; simp [h1]
  case hN2 => wsimp; exact ⟨2, by decide, le_rfl, by simp⟩
  case hdisch =>
    ext ⟨a, r, p⟩; wsimp; intro h1 h2 h3; subst h1 h2; rcases h3 with rfl | rfl | rfl <;> simp
  case hroot => wsimp

theorem typable : Typable P b := by
  obtain ⟨A', N', U', h⟩ := hprog
  exact ⟨A', N', U', _, h⟩

theorem admitted : Admitted P b := ⟨hcons, hdecl, hsb, typable⟩

/-! ### The run: seven steps -/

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
/-- The cursor after the first field: `c₀[(MkPair,1) := ⟨1⟩]`. -/
def c1 : Cursor := c0.replace k1 (cz 1)
/-- The cursor after the second field: `c₁[(MkPair,2) := ⟨1⟩]`. -/
def c2 : Cursor := c1.replace k2 (cz 1)
/-- After the first D-LetLoc-Advance-Field, fresh atom `F1`: `F1^R ↦ c₁`. -/
def M1 : MEnv := Function.update M0 ⟨aF1, ρ0⟩ (some c1)
/-- After the second, fresh atom `F2`: `F2^R ↦ c₂`. -/
def M2 : MEnv := Function.update M1 ⟨aF2, ρ0⟩ (some c2)

/-- The final store. -/
def SFin : Store := [(⟨ρ1, 0⟩, kMkP), (⟨ρ2, 0⟩, kMkP), (⟨ρ0, 0⟩, kMkPair)]
def eFin : Expr := .val (.locval ⟨aL, ρ0⟩)

/-- The traversal of a written payload `MkP` at `ρ`, from `⟨0⟩` to `⟨1⟩`. -/
def vwfP (S : Store) (ρ : Pos) (h : Holds S ρ 0 kMkP) : VWF decls S ρ (cz 0) tP (cz 1) :=
  VWF.data ρ 0 (fun _ => none) tP kMkP [] 0 0 (fun _ => cz 0) (fun j => j.elim0)
    (fun j => j.elim0) (fun _ => cz 1) (isCursor_P 0) h inC_MkP rfl rfl rfl (fun j => j.elim0)
    (fun j => j.elim0) (fun j => j.elim0) rfl (fun k => k.elim0)

theorem proj_c0 : c0.proj [k1] = some (cz 0) := by simp [c0, cPair, Cursor.proj]
theorem proj_c1 : c1.proj [k2] = some (cz 0) := by
  simp [c1, c0, cPair, Cursor.proj, Cursor.replace]

theorem M0_root : M0 ⟨aL, ρ0⟩ = some c0 := by simp [M0, initM, Loc.root, ρ0]
theorem M1_root : M1 ⟨aL, ρ0⟩ = some c0 := by
  rw [M1, Function.update_of_ne (by simp [aL, aF1])]; exact M0_root
theorem M1_F1 : M1 ⟨aF1, ρ0⟩ = some c1 := by simp [M1]
theorem M2_root : M2 ⟨aL, ρ0⟩ = some c0 := by
  rw [M2, Function.update_of_ne (by simp [aL, aF2])]; exact M1_root

theorem notin_M0_atoms {a : Atom} (ha : a ≠ aL) : a ∉ M0.atoms := by
  rintro ⟨l, hl, he⟩
  by_cases h : l = Loc.root aL rR
  · subst h; exact ha he.symm
  · simp [M0, initM, Function.update_of_ne h] at hl

theorem notin_M1_atoms {a : Atom} (ha : a ≠ aL) (ha' : a ≠ aF1) : a ∉ M1.atoms := by
  rintro ⟨l, hl, he⟩
  by_cases h : l = ⟨aF1, ρ0⟩
  · subst h; exact ha' he.symm
  · simp only [M1, Function.update_of_ne h] at hl; exact notin_M0_atoms ha ⟨l, hl, he⟩

/-- The run, in exactly 7 steps. -/
theorem run_steps : SoCal.Exec.NSteps P.decls P.funs 7 (programTheta P b) [] (initM b c0) P.main
    (programTheta P b) SFin M2 eFin := by
  -- 1. D-DataConstructor `MkP` at `L^{R.(MkPair,1)}`, under `let p1`
  refine ns_cons ⟨Step.ctx (.letC vp1 ⟨tP, l1⟩ .hole _) _ _ _ (.datacon kMkP l1 []) _ _ _ _
    (BStep.dataCon (programTheta P b) [] M0 kMkP l1 [] 0 (fun _ => none)
      ⟨[], [k1], tPair, tPair, c0, M0_root, rfl, hΘ, .nil _,
        (pathOf_iff _ _).2 (.inr ⟨rfl, .inl rfl⟩), proj_c0⟩)⟩ rfl ?_
  -- 2. D-Let-Val for `p1`
  refine ns_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))⟩
    (e₁' := .letE vp2 ⟨tP, l2⟩ (.datacon kMkP l2 [])
      (.letloc ⟨aL1, ρ0⟩ (.advField ⟨aL, ρ0⟩ kMkPair 1 ⟨tP, ⟨aL, ρ0.child ⟨kMkPair, 1⟩⟩⟩)
        (.letloc ⟨aL2, ρ0⟩ (.advField ⟨aL1, ρ0⟩ kMkPair 2 ⟨tP, ⟨aL, ρ0.child ⟨kMkPair, 2⟩⟩⟩)
          (.datacon kMkPair ⟨aL, ρ0⟩ [.locval l1, .var vp2]))))
    (by simp [Ctx.fill, Expr.subst1, Expr.substV, Val.substV, vecSubst, dropVars, rangeVars,
      Expr.freeVars, Val.vars, renameBinders, overlay, vp1, vp2, ρ0, ρ1, ρ2, k1, k2, Pos.child, l1, l2]) ?_
  -- 3. D-DataConstructor `MkP` at `L^{R.(MkPair,2)}`, under `let p2`
  refine ns_cons ⟨Step.ctx (.letC vp2 ⟨tP, l2⟩ .hole _) _ _ _ (.datacon kMkP l2 []) _ _ _ _
    (BStep.dataCon (programTheta P b) _ M0 kMkP l2 [] 0 (fun _ => none)
      ⟨[], [k2], tPair, tPair, c0, M0_root, rfl, hΘ, .nil _,
        (pathOf_iff _ _).2 (.inr ⟨rfl, .inr rfl⟩), by simp [c0, cPair, Cursor.proj, cz]⟩)⟩ rfl ?_
  -- 4. D-Let-Val for `p2`
  refine ns_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))⟩
    (e₁' := .letloc ⟨aL1, ρ0⟩ (.advField ⟨aL, ρ0⟩ kMkPair 1 ⟨tP, ⟨aL, ρ0.child ⟨kMkPair, 1⟩⟩⟩)
        (.letloc ⟨aL2, ρ0⟩ (.advField ⟨aL1, ρ0⟩ kMkPair 2 ⟨tP, ⟨aL, ρ0.child ⟨kMkPair, 2⟩⟩⟩)
          (.datacon kMkPair ⟨aL, ρ0⟩ [.locval l1, .locval l2])))
    (by simp [Ctx.fill, Expr.subst1, Expr.substV, Val.substV, vecSubst, vp2]) ?_
  -- 5. D-LetLoc-Advance-Field for `L1`, fresh atom `F1`: traverse the `MkP` at `R.(MkPair,1)`
  refine ns_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _
    (BStep.letLocField (hwo := by decide) (programTheta P b) _ M0 aL1 aL aL ρ0 kMkPair 1 tP _ aF1 c0 (cz 0) (cz 1)
      ⟨[], [], tPair, tPair, c0, M0_root, rfl, hΘ, .nil _, .nil _, rfl⟩ proj_c0
      (vwfP _ _ ⟨0, rfl⟩) ⟨notin_M0_atoms (by decide), by decide, by simp [funsAtoms]⟩ (by open_atom))⟩
    (e₁' := .letloc ⟨aL2, ρ0⟩ (.advField ⟨aF1, ρ0⟩ kMkPair 2 ⟨tP, ⟨aL, ρ0.child ⟨kMkPair, 2⟩⟩⟩)
          (.datacon kMkPair ⟨aL, ρ0⟩ [.locval l1, .locval l2]))
    (by simp [Ctx.fill, AtomRen.expr, Expr.mapLocs, AtomRen.loc, Loc.mapAtom, Atom.rename,
      Val.mapLocs, LocExpr.mapLocs, LTy.mapLoc, l1, l2, aL, aL1, aL2, aF1]) ?_
  -- 6. D-LetLoc-Advance-Field for `L2` from `F1^R`, fresh atom `F2`: traverse the `MkP` at
  --    `R.(MkPair,2)`, from the cursor the first advance produced
  refine ns_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _
    (BStep.letLocField (hwo := by decide) (programTheta P b) _ M1 aL2 aF1 aL ρ0 kMkPair 2 tP _ aF2 c1 (cz 0) (cz 1)
      ⟨[], [], tPair, tPair, c1, M1_F1, rfl, hΘ, .nil _, .nil _, rfl⟩ proj_c1
      (vwfP _ _ ⟨1, rfl⟩) ⟨notin_M1_atoms (by decide) (by decide), by decide,
        by simp [funsAtoms]⟩ (by open_atom))⟩
    (e₁' := .datacon kMkPair ⟨aL, ρ0⟩ [.locval l1, .locval l2])
    (by simp [Ctx.fill, AtomRen.expr, Expr.mapLocs, AtomRen.loc, Loc.mapAtom, Atom.rename,
      Val.mapLocs, l1, l2, aL, aL2, aF2]) ?_
  -- 7. D-DataConstructor `MkPair` at `L^R`
  exact ns_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _
    (BStep.dataCon (programTheta P b) _ M2 kMkPair ⟨aL, ρ0⟩ _ 0 _
      ⟨[], [], tPair, tPair, c0, M2_root, rfl, hΘ, .nil _, .nil _, rfl⟩)⟩
    rfl (.zero _ _ _ _)

theorem run : MultiStep P.decls P.funs (programTheta P b) [] (initM b c0) P.main
    (programTheta P b) SFin M2 eFin :=
  run_steps.multi

/-- The final store: the two payloads, then `MkPair` at `R.ε[0]`. -/
theorem final_store : SFin =
    [(⟨⟨rR, [⟨kMkPair, 1⟩]⟩, 0⟩, kMkP), (⟨⟨rR, [⟨kMkPair, 2⟩]⟩, 0⟩, kMkP),
      (⟨⟨rR, []⟩, 0⟩, kMkPair)] := rfl

/-- The factored-field cursors `d₀ = c₀, d₁ = c₁, d₂ = c₂` of the read-back. -/
def dseq (j : Fin 3) : Cursor := if j.1 = 0 then c0 else if j.1 = 1 then c1 else c2

/-- The traversal of `Pair` from the zero cursor at `R.ε` over the final store:
it reads `MkPair` at `R.ε[0]`, then both payloads, and ends at `c₂` advanced
past the tag. -/
def vwfResult : VWF decls SFin ρ0 c0 tPair c2.tagNext :=
  VWF.data ρ0 0 _ tPair kMkPair [tP, tP] 2 0 dseq (fun _ => cz 0) (fun _ => cz 1)
    (fun _ => c2.tagNext) (isCursor_Pair 0 _ _ (isCursor_P 0) (isCursor_P 0))
    ⟨2, rfl⟩ inC_MkPair (by simp) rfl rfl
    (fun j => match j with
      | ⟨0, _⟩ => proj_c0
      | ⟨1, _⟩ => proj_c1)
    (fun j => match j with
      | ⟨0, _⟩ => vwfP SFin _ ⟨0, rfl⟩
      | ⟨1, _⟩ => vwfP SFin _ ⟨1, rfl⟩)
    (fun j => match j with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl) rfl (fun k => k.elim0)

theorem result_reads : Nonempty (VWF decls SFin ρ0 c0 tPair c2.tagNext) := ⟨vwfResult⟩

/-- The traversal reads exactly `R.ε[0]` (`MkPair`), `R.(MkPair,1)[0]` and
`R.(MkPair,2)[0]` (both `MkP`). -/
theorem result_tags : vwfResult.reads = {⟨ρ0, 0⟩, ⟨ρ1, 0⟩, ⟨ρ2, 0⟩} ∧
    Holds SFin ρ0 0 kMkPair ∧ Holds SFin ρ1 0 kMkP ∧ Holds SFin ρ2 0 kMkP := by
  refine ⟨?_, ⟨2, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
  ext a
  simp only [vwfResult, vwfP, VWF.reads]
  simp [Fin.exists_fin_two]
  simp [VWF.reads]; rfl

/-! ### Type safety, instantiated -/

theorem safe_initial : CfgWF P.decls P.funs (programTheta P b) b [] (initM b c0) P.main tPair := by
  obtain ⟨A', N', U', ⟨Dp⟩⟩ := hprog
  exact (thm_type_safety hcons hdecl hsb Dp hzero (.refl _ _ _ _)).2.1

theorem safe_final : Theta.Ext (programTheta P b) (programTheta P b) ∧
    CfgWF P.decls P.funs (programTheta P b) b SFin M2 eFin tPair ∧ eFin.IsVal := by
  obtain ⟨A', N', U', ⟨Dp⟩⟩ := hprog
  have h := thm_type_safety hcons hdecl hsb Dp hzero run
  exact ⟨h.1, h.2.1, trivial⟩

/-! ### The catalog's claims

Each theorem below states one claim of `mechanization/examples/programs/L06.claims.json` in the
shape `SoCal.Examples.Claim` gives its kind; `SoCal.Examples.Programs.Claims` (generated) checks it
against the claims file. Admission is `admitted` itself. -/

section claims

open SoCal.Exec

/-- Claim `L06.execution`: the run `run_steps` reaches `locval(L^R)` in exactly 7 steps; its final
store `SFin` (`final_store`) has these events, all at `R`, writes no address twice, and reads `MkPair(MkP, MkP)`
(`vwfResult`): one final configuration. -/
theorem claim_execution : Claim.ExecStepsStore P b 7 3
    [(⟨⟨rR, [⟨kMkPair, 1⟩]⟩, 0⟩, kMkP), (⟨⟨rR, [⟨kMkPair, 2⟩]⟩, 0⟩, kMkP),
      (⟨⟨rR, []⟩, 0⟩, kMkPair)]
    (.node kMkPair [.node kMkP [], .node kMkP []]) :=
  ⟨c0, hzero, _, _, _, run_steps, rfl, rfl, by decide, _, vwfResult, rfl⟩

/-- Claim `L06.type-safety`: `thm_type_safety` from the initial configuration (`safe_initial`
and `safe_final` are its instances at the first and last configurations of `run`). -/
theorem claim_type_safety : Claim.TypeSafety P b := Claim.TypeSafety.of_admitted admitted hzero

end claims

end SoCal.Examples.Legal.L06
