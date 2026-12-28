/-
L15 (legal source program): a one-element list, `Cons MkP Nil`.

Purpose. The first example with a factored field. `Cons P List` has a
factored field 1 (of type `P`, stored in the sub-region position
`R.(Cons,1)`) and a self-recursive field 2 (stored inline at `R`). The
element `MkP` is written at `L^{R.(Cons,1)}` first; `advanceField` then moves
past it to `L1^R`, `advanceTags` past the `Cons` tag to `L2^R`, where `Nil` is
written; finally `Cons` is written at `L^R` with its two arguments. This
exercises T-DataConstructor's chain premises at `m = 1, p = 1`:
`C(L_1) = advanceField L_0^R (Cons,1) beyond P@L^{R.(Cons,1)}` (with
`L_0 = L`), `C(L'_0) = advanceTags L_1^R for Cons`, and
`A(R.ε) = L'_{p-1} = L2`; T-LetLoc-Advance-Field (its field written, so
`L^{R.(Cons,1)} ∈ Σ ∩ U`); T-LetLoc-Advance-Tags after a field chain
(`root_C(L1^R) = L^R`, and `C ⊢ L^R ↣_{Cons,2} L1^R`); and at run time
D-LetLoc-Advance-Field, which traverses the `MkP` at `R.(Cons,1)[0]`.

Listing: generated from `mechanization/examples/programs/L15.program.json` on
`mechanization/examples/legal/L15-list-cons.md` (atoms `L` = `aL`, `L1` = `aL1`, `L2` = `aL2`;
region `R` = `rR`; variables `p` = `vp`, `n` = `vn`). The program data (`decls`, `main`, `P`, `b`
and the symbols) is generated into `SoCal.Examples.Programs.L15`; `main_eq` checks that `main` is
`tail0`'s template at the program's own atoms.

Classification: legal source program. Proved: `Admitted P b`; a seven-step
run to `locval(L^R)` (`run_steps`, exactly seven; `run` is its uncounted form); final store
`[(R.(Cons,1)[0], MkP), (R.ε[1], Nil), (R.ε[0], Cons)]`; a traversal of
`List` from the zero cursor reading `Cons` at `R.ε[0]`, its field 1 `MkP` at
`R.(Cons,1)[0]` and its field 2 `Nil` at `R.ε[1]`; `thm_type_safety` at the
initial and final configurations.
-/
import SoCal.Examples.CommonSafety
import SoCal.Examples.ClaimShapes
import SoCal.Examples.Programs.L15

namespace SoCal.Examples.Legal.L15

open SoCal SoCal.Examples

/-- The key `(Cons,1)` of the factored field. -/
def kC1 : Key := ⟨kCons, 1⟩
/-- The fresh atoms the two `letloc` steps pick for `L1` and `L2`. -/
def aF1 : Atom := ⟨3⟩
def aF2 : Atom := ⟨4⟩
def ρ0 : Pos := ⟨rR, []⟩
/-- `R.(Cons,1)`. -/
def ρ1 : Pos := ⟨rR, [kC1]⟩

/-- The part after `letloc L2^R`, at atoms `a1`, `a2` for `L1`, `L2`, with
`p`'s value `v`. -/
def tail2 (a2 : Atom) (v : Val) : Expr :=
  .letE vn ⟨tList, Loc.root a2 rR⟩ (.datacon kNil (Loc.root a2 rR) [])
    (.datacon kCons (Loc.root aL rR) [v, .var vn])

def tail1 (a1 : Atom) (v : Val) : Expr :=
  .letloc (Loc.root aL2 rR) (.advTags (Loc.root a1 rR) kCons) (tail2 aL2 v)

def tail0 (v : Val) : Expr :=
  .letloc (Loc.root aL1 rR) (.advField (Loc.root aL rR) kCons 1 ⟨tP, ⟨aL, ρ1⟩⟩) (tail1 aL1 v)

/-- The generated `main` is `tail0`'s template at `p`. -/
theorem main_eq : main = .letE vp ⟨tP, ⟨aL, ρ1⟩⟩ (.datacon kMkP ⟨aL, ρ1⟩ []) (tail0 (.var vp)) := rfl

def none0 : Key → Option Cursor := fun _ => none
/-- The zero cursor of `List`: `⟨0⟩` with `(Cons,1) ↦ ⟨0⟩`. -/
def sub0 : Key → Option Cursor := fun κ => if κ = kC1 then some (.mk 0 none0) else none
def c0 : Cursor := .mk 0 sub0

@[simp] theorem P_decls : P.decls = decls := rfl
@[simp] theorem P_funs : P.funs = [] := rfl
@[simp] theorem P_main : P.main = main := rfl
@[simp] theorem b_R : b.R = rR := rfl
@[simp] theorem b_L : b.L = aL := rfl
@[simp] theorem b_τ : b.τ = tList := rfl

/-! ### Datatype facts -/

theorem inCtors_iff (τ : Ty) (K : Con) (τs : List Ty) :
    InCtors decls τ K τs ↔ (τ = tP ∧ K = kMkP ∧ τs = []) ∨
      (τ = tList ∧ ((K = kNil ∧ τs = []) ∨ (K = kCons ∧ τs = [tP, tList]))) := by
  constructor
  · rintro ⟨d, hd, rfl, hK⟩
    simp only [decls, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp at hK; obtain ⟨rfl, rfl⟩ := hK; exact .inl ⟨rfl, rfl, rfl⟩
    · simp at hK; rcases hK with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, .inl ⟨rfl, rfl⟩⟩
      · exact .inr ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩)
    · exact ⟨_, List.mem_cons_self .., rfl, by simp⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl, by simp⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl, by simp⟩

theorem inC_MkP : InCtors decls tP kMkP [] := (inCtors_iff _ _ _).2 (.inl ⟨rfl, rfl, rfl⟩)
theorem inC_Nil : InCtors decls tList kNil [] := (inCtors_iff _ _ _).2 (.inr ⟨rfl, .inl ⟨rfl, rfl⟩⟩)
theorem inC_Cons : InCtors decls tList kCons [tP, tList] :=
  (inCtors_iff _ _ _).2 (.inr ⟨rfl, .inr ⟨rfl, rfl⟩⟩)

theorem tof_C1 : TypeOfField decls kCons 1 tP := by
  refine ⟨tList, [tP, tList], inC_Cons, fun τ₂ τs₂ h => ?_, le_rfl, rfl⟩
  rw [inCtors_iff] at h
  rcases h with ⟨-, h, -⟩ | ⟨rfl, ⟨h, -⟩ | ⟨-, rfl⟩⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact ⟨rfl, rfl⟩

theorem tof_iff {K : Con} {j : ℕ} {τ : Ty} : TypeOfField decls K j τ →
    (K = kCons ∧ j = 1 ∧ τ = tP) ∨ (K = kCons ∧ j = 2 ∧ τ = tList) := by
  rintro ⟨τ₀, τs, h, -, hj, hτ⟩
  rw [inCtors_iff] at h
  rcases h with ⟨-, -, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨rfl, rfl⟩⟩
  · simp at hτ
  · simp at hτ
  · rcases j with _ | _ | _ | j
    · omega
    · simp at hτ; exact .inl ⟨rfl, rfl, hτ.symm⟩
    · simp at hτ; exact .inr ⟨rfl, rfl, hτ.symm⟩
    · simp at hτ

theorem not_inFac_P (κ : Key) : ¬ InFac decls tP κ := by
  rintro ⟨τs, τj, hK, -, hj, -⟩
  rw [inCtors_iff] at hK
  rcases hK with ⟨-, -, rfl⟩ | ⟨h, -⟩
  · simp at hj
  · exact absurd h (by decide)

theorem inFac_List (κ : Key) : InFac decls tList κ ↔ κ = kC1 := by
  constructor
  · rintro ⟨τs, τj, hK, h1, hj, hne⟩
    rw [inCtors_iff] at hK
    rcases hK with ⟨h, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨hK, rfl⟩⟩
    · exact absurd h (by decide)
    · simp at hj
    · obtain ⟨K, j⟩ := κ
      simp only at hK h1 hj; subst hK
      rcases j with _ | _ | _ | j
      · omega
      · rfl
      · simp at hj; exact absurd hj.symm hne
      · simp at hj
  · rintro rfl; exact ⟨[tP, tList], tP, inC_Cons, le_rfl, rfl, by decide⟩

theorem pathOf_P (π : Path) : PathOf decls tP π ↔ π = [] := by
  constructor
  · rintro (_ | ⟨_, _, _, _, h, _, _⟩)
    · rfl
    · exact absurd h (not_inFac_P _)
  · rintro rfl; exact .nil _

theorem pathOf_List (π : Path) : PathOf decls tList π ↔ π = [] ∨ π = [kC1] := by
  constructor
  · rintro (_ | ⟨_, τj, κ, π, h, ht, hp⟩)
    · exact .inl rfl
    · rw [inFac_List] at h; subst h
      rcases tof_iff ht with ⟨-, -, rfl⟩ | ⟨-, h, -⟩
      · rw [pathOf_P] at hp; subst hp; exact .inr rfl
      · exact absurd h (by decide)
  · rintro (rfl | rfl)
    · exact .nil _
    · exact .cons _ _ _ _ ((inFac_List _).2 rfl) tof_C1 (.nil _)

theorem typeAt_P {π : Path} {τ : Ty} : TypeAt decls tP π τ ↔ π = [] ∧ τ = tP := by
  constructor
  · rintro (_ | ⟨_, _, _, _, _, h, _, _⟩)
    · exact ⟨rfl, rfl⟩
    · exact absurd h (not_inFac_P _)
  · rintro ⟨rfl, rfl⟩; exact .nil _

theorem typeAt_List {π : Path} {τ : Ty} :
    TypeAt decls tList π τ ↔ (π = [] ∧ τ = tList) ∨ (π = [kC1] ∧ τ = tP) := by
  constructor
  · rintro (_ | ⟨_, τj, _, κ, π, h, ht, hp⟩)
    · exact .inl ⟨rfl, rfl⟩
    · rw [inFac_List] at h; subst h
      rcases tof_iff ht with ⟨-, -, rfl⟩ | ⟨-, h, -⟩
      · rw [typeAt_P] at hp; obtain ⟨rfl, rfl⟩ := hp; exact .inr ⟨rfl, rfl⟩
      · exact absurd h (by decide)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .nil _
    · exact .cons _ _ _ _ _ ((inFac_List _).2 rfl) tof_C1 (.nil _)

theorem packs_iff {a c : Ty} : Packs decls a c → a = tList ∧ c = tP := by
  rintro ⟨K, τs, hK, hc, hne⟩
  rw [inCtors_iff] at hK
  rcases hK with ⟨-, -, rfl⟩ | ⟨rfl, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
  · simp at hc
  · simp at hc
  · simp at hc; rcases hc with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exact absurd rfl hne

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
      · simp at hτ'
        rcases hτ' with rfl | rfl
        · exact ⟨_, List.mem_cons_self .., rfl⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl⟩
  ordered := by
    intro d hd K τs hK
    simp [decls] at hd
    rcases hd with rfl | rfl
    · simp at hK; obtain ⟨-, rfl⟩ := hK
      exact ⟨0, le_rfl, fun j hj => absurd hj (Nat.not_lt_zero _), fun j _ h => absurd h (by simp)⟩
    · simp at hK
      rcases hK with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact ⟨0, le_rfl, fun j hj => absurd hj (Nat.not_lt_zero _), fun j _ h => absurd h (by simp)⟩
      · refine ⟨1, by simp, fun j hj h => ?_, fun j hj h => ?_⟩
        · obtain rfl : j = 0 := by omega
          simp [tP, tList]
        · obtain rfl : j = 1 := by simp at h; omega
          rfl
  acyclic := by
    intro τ h
    have h1 : ∀ {a c}, Relation.TransGen (Packs decls) a c → a = tList := by
      intro a c h
      induction h with
      | single h => exact (packs_iff h).1
      | tail _ _ ih => exact ih
    have h2 : ∀ {a c}, Relation.TransGen (Packs decls) a c → c = tP := by
      intro a c h
      cases h with
      | single h => exact (packs_iff h).2
      | tail _ h => exact (packs_iff h).2
    exact absurd ((h1 h).symm.trans (h2 h)) (by decide)
  inhabited := by
    intro d hd; simp [decls] at hd; rcases hd with rfl | rfl <;> simp

@[simp] theorem nf_Cons : numFactored [tP, tList] tList = 1 := by decide
@[simp] theorem nf_nil (τ : Ty) : numFactored [] τ = 0 := rfl

@[simp] theorem kC1_fold : (⟨kCons, 1⟩ : Key) = kC1 := rfl
@[simp] theorem kC1_con : kC1.con = kCons := rfl
@[simp] theorem kCons_ne_kNil : kCons ≠ kNil := by decide
@[simp] theorem kCons_ne_kMkP : kCons ≠ kMkP := by decide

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
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl⟩

theorem hsb : SinglyBound P.main P.funs b.L b.R := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro ab hab
    simp [P, main, Expr.atomBinders] at hab
    rcases hab with rfl | rfl <;> decide
  · intro rb hrb
    simp [P, main, Expr.regionBinders] at hrb
  · intro i hi; simp [P] at hi

theorem hΘ : programTheta P b rR = some tList := programTheta_boot hcons

theorem theta_iff {R : Region} {τ : Ty} : programTheta P b R = some τ ↔ R = rR ∧ τ = tList := by
  constructor
  · intro h
    have := brel_of_programTheta h
    simpa [BRel, P, main, tail0, tail1, tail2, b, Expr.letregions] using this
  · rintro ⟨rfl, rfl⟩; exact hΘ

theorem regPath_iff {R : Region} {π : Path} :
    RegPath decls (programTheta P b) R π ↔ R = rR ∧ (π = [] ∨ π = [kC1]) := by
  simp [RegPath, theta_iff, pathOf_List]

theorem inDesc_iff {R : Region} {π π' : Path} :
    InDesc decls (programTheta P b) R π π' ↔
      R = rR ∧ ((π = [] ∧ (π' = [] ∨ π' = [kC1])) ∨ (π = [kC1] ∧ π' = [kC1])) := by
  constructor
  · rintro ⟨τR, τp, πc, h1, h2, h3, rfl⟩
    obtain ⟨rfl, rfl⟩ := theta_iff.1 h1
    rcases typeAt_List.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases (pathOf_List _).1 h3 with rfl | rfl <;> simp
    · obtain rfl := (pathOf_P _).1 h3; simp
  · rintro ⟨rfl, (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact ⟨tList, tList, [], hΘ, .nil _, .nil _, rfl⟩
    · exact ⟨tList, tList, [kC1], hΘ, .nil _, (pathOf_List _).2 (.inr rfl), rfl⟩
    · exact ⟨tList, tP, [], hΘ, typeAt_List.2 (.inr ⟨rfl, rfl⟩), .nil _, rfl⟩

theorem isZero_P : IsZeroCursor decls tP (.mk 0 none0) :=
  .mk _ _ (fun _ => tP) (fun κ => by simpa [none0] using not_inFac_P κ) (by simp [none0])
    (by simp [none0])

theorem hzero : IsZeroCursor P.decls b.τ c0 := by
  refine .mk _ _ (fun _ => tP) (fun κ => ?_) (fun κ c' h => ?_) (fun κ c' h => ?_)
  · show _ ↔ InFac decls tList κ
    rw [inFac_List]; by_cases h : κ = kC1 <;> simp [sub0, h]
  · by_cases hk : κ = kC1
    · subst hk; show TypeOfField decls kCons 1 tP; exact tof_C1
    · simp [sub0, hk] at h
  · by_cases hk : κ = kC1
    · simp [sub0, hk] at h; subst h; exact isZero_P
    · simp [sub0, hk] at h

attribute [local simp] regPath_iff inDesc_iff theta_iff hΘ pathOf_List pathOf_P typeAt_List typeAt_P

local macro "wsimp" : tactic => `(tactic| simp [ρ0, ρ1, Loc.root, rootFamily, bootA, constFam,
  famDescUpdate, famUpdate, AEnv.set, Function.update_apply, InFieldLinks, LocExpr.IsAdvField,
  aL, aL1, aL2, rR, Pos.child, Pos.extend, Loc.mk.injEq, Pos.mk.injEq, AtomFreshEnvs, TEnv.atoms,
  LocSet.atoms, CEnv.atoms, AEnv.atoms, locAtoms, LocExpr.locs, AObs])

/-! ### The T-Program derivation -/

local notation "Θp" => programTheta P b

/-- The allocation families at `R` along the derivation. -/
noncomputable def F0 := constFam decls Θp rR aL
noncomputable def F1 := famDescUpdate decls Θp F0 rR [kC1] aL
noncomputable def F2 := famUpdate F1 [] aL1
noncomputable def F3 := famDescUpdate decls Θp F2 rR [] aL2
noncomputable def F4 := famDescUpdate decls Θp F3 rR [] aL2

/-- `L_j` of the final `Cons` write: `L_0 = L`, `L_1 = L1`. -/
def lsC (j : ℕ) : Atom := if j = 0 then aL else aL1


theorem F0_app (π : Path) : F0 π = if π = [] ∨ π = [kC1] then some aL else none := by
  unfold F0 constFam; simp [regPath_iff]

theorem F1_app (π : Path) : F1 π = F0 π := by
  unfold F1 famDescUpdate
  split_ifs with h
  · rw [inDesc_iff] at h
    obtain ⟨-, ⟨h, -⟩ | ⟨-, rfl⟩⟩ := h
    · simp at h
    · simp [F0_app]
  · rfl

theorem F2_app (π : Path) : F2 π = if π = [] then some aL1 else F0 π := by
  unfold F2 famUpdate; simp [Function.update_apply, F1_app]

theorem F3_app (π : Path) : F3 π = if π = [] ∨ π = [kC1] then some aL2 else none := by
  unfold F3 famDescUpdate; simp only [inDesc_iff, F2_app, F0_app]; split_ifs <;> simp_all

theorem F4_app (π : Path) : F4 π = if π = [] ∨ π = [kC1] then some aL2 else none := by
  unfold F4 famDescUpdate; simp only [inDesc_iff, F3_app]; split_ifs <;> simp_all

theorem F0_fold : constFam decls Θp rR aL = F0 := rfl
theorem F1_fold : famDescUpdate decls Θp F0 rR [kC1] aL = F1 := rfl
theorem F2_fold : famUpdate F1 [] aL1 = F2 := rfl
theorem F3_fold : famDescUpdate decls Θp F2 rR [] aL2 = F3 := rfl
theorem F4_fold : famDescUpdate decls Θp F3 rR [] aL2 = F4 := rfl

theorem ex_one {p : ℕ → Prop} : (∃ j, 1 ≤ j ∧ j ≤ 1 ∧ p j) ↔ p 1 := by
  constructor
  · rintro ⟨j, h1, h2, h⟩
    obtain rfl : j = 1 := by omega
    exact h
  · exact fun h => ⟨1, le_rfl, le_rfl, h⟩

theorem ex_lt_one {p : ℕ → Prop} : (∃ t, t < 1 ∧ p t) ↔ p 0 := by
  constructor
  · rintro ⟨t, h1, h⟩
    obtain rfl : t = 0 := by omega
    exact h
  · exact fun h => ⟨0, by omega, h⟩

syntax "wsimp2" (Lean.Parser.Tactic.location)? : tactic
macro_rules | `(tactic| wsimp2 $[$loc]?) => `(tactic| simp [ρ0, ρ1, Loc.root, rootFamily, bootA,
  F0_fold, F1_fold, F2_fold, F3_fold, F4_fold, F0_app, F1_app, F2_app, F3_app, F4_app,
  AEnv.set, Function.update_apply, InFieldLinks, LocExpr.IsAdvField,
  aL, aL1, aL2, rR, Pos.child, Pos.extend, Loc.mk.injEq, Pos.mk.injEq, AtomFreshEnvs, TEnv.atoms,
  LocSet.atoms, CEnv.atoms, AEnv.atoms, locAtoms, LocExpr.locs, AObs, lsC, ex_one, ex_lt_one] $[$loc]?)

theorem hprog : ∃ A' N' U', Nonempty
    (ProgType (programTheta P b) P b.R b.L A' N' U' ⟨tList, Loc.root aL rR⟩) := by
  refine ⟨_, _, _, ⟨ProgType.tProg _ _ _ _ tList wfDecl (fun i => absurd i.2 (by simp))
    List.nodup_nil ⟨by simp, by simp [main, Expr.locvals, Val.locvals]⟩ hΘ
    (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vp tP ⟨aL, ρ1⟩ _ _ _
      (HasType.tData _ _ _ _ _ _ kMkP aL ρ1 [] tP tList [] (fun _ => aL) (fun _ => aL) F0
        inC_MkP hΘ (typeAt_List.2 (.inr ⟨rfl, rfl⟩)) rfl rfl
        (fun j h1 h2 => absurd h2 (by simp; omega))
        (fun h => absurd h (by simp))
        (fun k h1 h2 => absurd h2 (by simp; omega))
        (by wsimp) (by wsimp)
        (fun j h1 h2 => absurd h2 (by simp; omega))
        (fun π' h hne => absurd ((pathOf_P _).1 h) hne)
        ⟨fun h => absurd h (by simp), fun _ => ⟨by wsimp, by wsimp⟩⟩
        (fun j h1 h2 => absurd h2 (by simp; omega))
        (fun t ht => absurd ht (by simp))
        (by wsimp; rfl)
        (fun j => absurd j.2 (by simp))
        (fun t => absurd t.2 (by simp)))
      (HasType.tAdvField _ _ _ _ _ _ _ _ _ aL1 aL aL ρ0 kCons 1 tP F1 (tail1 aL1 (.var vp))
        ⟨tList, Loc.root aL rR⟩ ?af_hA ?af_hN ?af_hS ?af_hU tof_C1 ?af_chain ?af_fresh ?af_N''
        (by wsimp) ?af_hF
        (HasType.tAdvTags _ _ _ _ _ _ _ _ _ aL2 aL1 aL ρ0 kCons tList tList [tP, tList] F2
          (tail2 aL2 (.var vp)) ⟨tList, Loc.root aL rR⟩ ?at_hA ?at_hN hΘ (.nil _) inC_Cons
          (by simp) ?at_root ?at_chain ?at_others ?at_fresh ?at_N'' (by wsimp) ?at_hF
          (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vn tList (Loc.root aL2 rR) _ _ _
            (HasType.tData _ _ _ _ _ _ kNil aL2 ρ0 [] tList tList [] (fun _ => aL2) (fun _ => aL2)
              F3 inC_Nil hΘ (.nil _) rfl rfl
              (fun j h1 h2 => absurd h2 (by simp; omega))
              (fun h => absurd h (by simp))
              (fun k h1 h2 => absurd h2 (by simp; omega))
              ?nil_hN ?nil_link
              (fun j h1 h2 => absurd h2 (by simp; omega))
              ?nil_below
              ⟨fun h => absurd h (by simp), fun _ => ⟨?nil_A, ?nil_hN'⟩⟩
              (fun j h1 h2 => absurd h2 (by simp; omega))
              (fun t ht => absurd ht (by simp))
              ?nil_hF
              (fun j => absurd j.2 (by simp))
              (fun t => absurd t.2 (by simp)))
            (HasType.tData _ _ _ _ _ _ kCons aL ρ0 [.var vp, .var vn] tList tList [tP, tList] lsC
              (fun _ => aL2) F4 inC_Cons hΘ (.nil _) rfl rfl
              ?c_fac ?c_tags ?c_after ?c_hN ?c_link ?c_Nchain ?c_below
              ⟨?c_A, fun h => absurd h (by simp)⟩ ?c_Ufac ?c_Uself ?c_hF
              (fun j => match j with
                | ⟨0, _⟩ => HasType.tVar _ _ _ _ _ _ vp tP tList ⟨aL, ρ1⟩ (by simp [vp, vn])
                    (by simp [ρ1]) hΘ (typeAt_List.2 (.inr ⟨rfl, rfl⟩)))
              (fun t => match t with
                | ⟨0, _⟩ => HasType.tVar _ _ _ _ _ _ vn tList tList (Loc.root aL2 rR) (by simp)
                    (by simp) hΘ (.nil _)))))))
    ?hdisch ?hroot⟩⟩
  case af_hF => simp only [AEnv.set, ρ0, ρ1, Function.update_self]; rfl
  case at_hF => simp only [AEnv.set, ρ0, ρ1, Function.update_self]; rfl
  case nil_hF => simp only [AEnv.set, ρ0, ρ1, Function.update_self]; rfl
  case c_hF => simp only [AEnv.set, ρ0, ρ1, Function.update_self]; rfl
  case af_hA =>
    refine ⟨regPath_iff.2 ⟨rfl, .inl rfl⟩, .inr ⟨F1, aL, ?_, by simp [F1_app, F0_app, ρ0], rfl⟩⟩
    simp only [AEnv.set, ρ0, ρ1, Function.update_self]; rfl
  case af_chain => exact ⟨le_rfl, rfl, fun _ => aL, rfl, rfl, fun k h1 h2 => absurd h2 (by omega)⟩
  case at_chain =>
    refine ⟨by simp, rfl, lsC, rfl, by simp [lsC], fun k h1 h2 => ?_⟩
    obtain rfl : k = 1 := by simp at h2; omega
    exact ⟨tP, tof_C1, by simp [lsC]⟩
  case at_root =>
    refine ⟨rfl, by wsimp2, 1, lsC, rfl, by simp [lsC], fun i h1 h2 => ?_⟩
    obtain rfl : i = 1 := by omega
    exact ⟨kCons, 1, ⟨tP, ⟨aL, ρ0.child ⟨kCons, 1⟩⟩⟩, by simp [lsC]⟩
  case af_N'' =>
    intro h
    exact h.1.2 ⟨1, le_rfl, by simp, by simp [lsC]⟩
  case c_fac =>
    intro j h1 h2 τj hj
    obtain rfl : j = 1 := by simp at h2; omega
    simp at hj; subst hj
    simp [lsC, aL1, aL2, Loc.root, ρ0]
  case c_after =>
    intro k h1 h2; simp at h2; omega
  case c_Nchain =>
    intro j h1 h2
    obtain rfl : j = 1 := by simp at h2; omega
    wsimp2
  case c_Ufac =>
    intro j h1 h2
    obtain rfl : j = 1 := by simp at h2; omega
    wsimp2
  case af_fresh =>
    refine ⟨by wsimp2, by wsimp2, by wsimp2, ?_, by wsimp2; intro x h; simp [h], by wsimp2⟩
    rintro ⟨R, F, π, hA, hF⟩
    simp only [AEnv.set, Function.update_apply, bootA, b_R, b_L] at hA
    split_ifs at hA <;> cases hA
    · change F1 π = _ at hF
      simp only [F1_app, F0_app] at hF; split_ifs at hF; simp [aL, aL1] at hF
    · change F0 π = _ at hF
      simp only [F0_app] at hF; split_ifs at hF; simp [aL, aL1] at hF
  case at_fresh =>
    refine ⟨by wsimp2, by wsimp2, ?_, ?_, by wsimp2; intro x h; simp [h], by wsimp2⟩
    · wsimp2
      intro x le h
      split_ifs at h with h1 h2 <;> cases h
      · subst h1; simp
      · subst h2; simp
    rintro ⟨R, F, π, hA, hF⟩
    simp only [AEnv.set, Function.update_apply, bootA, b_R, b_L] at hA
    split_ifs at hA <;> cases hA
    · change F2 π = _ at hF
      simp only [F2_app, F0_app] at hF; split_ifs at hF <;> simp [aL, aL1, aL2] at hF
    · change F1 π = _ at hF
      simp only [F1_app, F0_app] at hF; split_ifs at hF; simp [aL, aL2] at hF
    · change F0 π = _ at hF
      simp only [F0_app] at hF; split_ifs at hF; simp [aL, aL2] at hF
  case nil_below =>
    intro π' h hne Lx hmem
    rw [P_decls, pathOf_List] at h
    rcases h with rfl | rfl
    · exact absurd rfl hne
    · refine ⟨?_, kC1, [], rfl, by decide⟩
      wsimp2 at hmem
      exact hmem
  case c_below =>
    intro π' h hne Lx hmem
    rw [P_decls, pathOf_List] at h
    rcases h with rfl | rfl
    · exact absurd rfl hne
    · wsimp2 at hmem ⊢
  case hdisch =>
    ext ⟨a, r, p⟩; wsimp2
    rintro rfl rfl hp; rcases hp with rfl | rfl <;> simp_all
  case hroot => wsimp2
  -- the remaining membership and allocation-state side conditions
  all_goals first | (wsimp; done) | wsimp2

theorem typable : Typable P b := by
  obtain ⟨A', N', U', h⟩ := hprog
  exact ⟨A', N', U', _, h⟩

theorem admitted : Admitted P b := ⟨hcons, hdecl, hsb, typable⟩

/-! ### The run: seven steps (`run_steps`) -/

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

/-- `p`'s value once D-Let-Val has substituted it. -/
def vP : Val := .locval ⟨aL, ρ1⟩

/-- The sub-cursors after the `advanceField` step: `(Cons,1) ↦ ⟨1⟩`. -/
def sub1 : Key → Option Cursor := Function.update sub0 kC1 (some (.mk 1 none0))
/-- `c0[(Cons,1) := ⟨1⟩]`, the cursor D-LetLoc-Advance-Field binds `F1` to. -/
def c1 : Cursor := .mk 0 sub1

def M0 : MEnv := initM b c0
/-- After D-LetLoc-Advance-Field: `F1^R ↦ c0[(Cons,1) := ⟨1⟩]`. -/
def M1 : MEnv := Function.update M0 ⟨aF1, ρ0⟩ (some c1)
/-- After D-LetLoc-Advance-Tags: `F2^R ↦ tagNext(c1)`. -/
def M2 : MEnv := Function.update M1 ⟨aF2, ρ0⟩ (some c1.tagNext)

def S1 : Store := [(⟨ρ1, 0⟩, kMkP)]
def S2 : Store := S1 ++ [(⟨ρ0, 1⟩, kNil)]
def SFin : Store := S2 ++ [(⟨ρ0, 0⟩, kCons)]
def eFin : Expr := .val (.locval (Loc.root aL rR))

theorem isCursorP (i : ℕ) : IsCursor decls tP (.mk i none0) :=
  .mk _ _ _ (fun _ => tP) (fun κ => by simpa [none0] using not_inFac_P κ) (by simp [none0])
    (by simp [none0])

theorem isCursorList (i : ℕ) (j : ℕ) :
    IsCursor decls tList (.mk i fun κ => if κ = kC1 then some (.mk j none0) else none) := by
  refine .mk _ _ _ (fun _ => tP) (fun κ => ?_) (fun κ c' h => ?_) (fun κ c' h => ?_)
  · rw [inFac_List]; by_cases h : κ = kC1 <;> simp [h]
  · by_cases hk : κ = kC1
    · subst hk; exact tof_C1
    · simp [hk] at h
  · by_cases hk : κ = kC1
    · simp [hk] at h; subst h; exact isCursorP j
    · simp [hk] at h

theorem sub1_eq : sub1 = fun κ => if κ = kC1 then some (.mk 1 none0) else none := by
  funext κ; by_cases h : κ = kC1 <;> simp [sub1, sub0, h]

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

theorem subst_p : (tail0 (.var vp)).subst1 vp vP = tail0 vP := by
  simp [tail0, tail1, tail2, Expr.subst1, Expr.substV, Val.substV, vecSubst, dropVars, rangeVars,
    Expr.freeVars, Val.vars, renameBinders, overlay, vP, vp, vn]

theorem ren_L1 : AtomRen.expr aL1 aF1 (tail1 aL1 vP) = tail1 aF1 vP := by
  simp [AtomRen.expr, tail1, tail2, Expr.mapLocs, AtomRen.loc, Loc.mapAtom, Atom.rename, Loc.root,
    LTy.mapLoc, Val.mapLocs, LocExpr.mapLocs, vP, aL, aL1, aL2, aF1]

theorem ren_L2 : AtomRen.expr aL2 aF2 (tail2 aL2 vP) = tail2 aF2 vP := by
  simp [AtomRen.expr, tail2, Expr.mapLocs, AtomRen.loc, Loc.mapAtom, Atom.rename, Loc.root,
    LTy.mapLoc, Val.mapLocs, vP, aL, aL2, aF2]

/-- The traversal of the `MkP` at `R.(Cons,1)[0]`. -/
def vwfMkP (S : Store) (h : Holds S ρ1 0 kMkP) : VWF decls S ρ1 (.mk 0 none0) tP (.mk 1 none0) :=
  VWF.data ρ1 0 none0 tP kMkP [] 0 0 (fun _ => .mk 0 none0) (fun j => j.elim0) (fun j => j.elim0)
    (fun _ => .mk 1 none0) (isCursorP 0) h inC_MkP rfl rfl rfl (fun j => j.elim0) (fun j => j.elim0)
    (fun j => j.elim0) rfl (fun k => k.elim0)

/-- The run, in exactly seven steps. -/
theorem run_steps : SoCal.Exec.NSteps P.decls P.funs 7 (programTheta P b) [] (initM b c0) P.main
    (programTheta P b) SFin M2 eFin := by
  -- 1. D-DataConstructor `MkP` at `L^{R.(Cons,1)}`, under `let p`
  refine ns_cons ⟨Step.ctx (.letC vp ⟨tP, ⟨aL, ρ1⟩⟩ .hole _) _ _ _
    (.datacon kMkP ⟨aL, ρ1⟩ []) _ _ _ _
    (BStep.dataCon (programTheta P b) [] M0 kMkP ⟨aL, ρ1⟩ [] 0 none0
      ⟨[], [kC1], tList, tList, c0, by simp [M0, initM, Loc.root, ρ1], rfl, hΘ, .nil _,
        (pathOf_List _).2 (.inr rfl), by simp [c0, Cursor.proj, sub0]⟩)⟩
    rfl ?_
  -- 2. D-Let-Val for `p`
  refine ns_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))⟩
    (e₁' := tail0 vP) subst_p ?_
  -- 3. D-LetLoc-Advance-Field, fresh atom `F1`, traversing the `MkP`
  refine ns_cons ⟨Step.ctx .hole _ _ _ (tail0 vP) _ _ _ _
    (BStep.letLocField (hwo := by decide) (programTheta P b) S1 M0 aL1 aL aL ρ0 kCons 1 tP (tail1 aL1 vP) aF1 c0
      (.mk 0 none0) (.mk 1 none0)
      ⟨[], [], tList, tList, c0, rfl, rfl, hΘ, .nil _, .nil _, rfl⟩
      (by simp [c0, Cursor.proj, sub0]) (vwfMkP S1 ⟨0, rfl⟩)
      ⟨notin_M0_atoms (by decide), by decide, by simp [funsAtoms]⟩ (by open_atom))⟩
    (e₁' := tail1 aF1 vP) ren_L1 ?_
  -- 4. D-LetLoc-Advance-Tags, fresh atom `F2`
  refine ns_cons ⟨Step.ctx .hole _ _ _ (tail1 aF1 vP) _ _ _ _
    (BStep.letLocTags (programTheta P b) S1 M1 aL2 aF1 ρ0 kCons (tail2 aL2 vP) aF2 c1
      ⟨[], [], tList, tList, c1, by simp [M1, ρ0], rfl, hΘ, .nil _, .nil _, rfl⟩
      ⟨notin_M1_atoms (by decide) (by decide), by decide, by simp [funsAtoms]⟩ (by open_atom))⟩
    (e₁' := tail2 aF2 vP) ren_L2 ?_
  -- 5. D-DataConstructor `Nil` at `F2^R`, under `let n`
  refine ns_cons ⟨Step.ctx (.letC vn ⟨tList, Loc.root aF2 rR⟩ .hole _) _ _ _
    (.datacon kNil (Loc.root aF2 rR) []) _ _ _ _
    (BStep.dataCon (programTheta P b) S1 M2 kNil (Loc.root aF2 rR) [] 1 sub1
      ⟨[], [], tList, tList, c1.tagNext, by simp [M2, Loc.root, ρ0], rfl, hΘ, .nil _, .nil _,
        rfl⟩)⟩
    rfl ?_
  -- 6. D-Let-Val for `n`
  refine ns_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))⟩
    (e₁' := .datacon kCons (Loc.root aL rR) [vP, .locval (Loc.root aF2 rR)])
    (by simp [Ctx.fill, Expr.subst1, Expr.substV, Val.substV, vecSubst, vP, vn]) ?_
  -- 7. D-DataConstructor `Cons` at `L^R`
  exact ns_cons ⟨Step.ctx .hole _ _ _ (.datacon kCons (Loc.root aL rR) [vP, .locval (Loc.root aF2 rR)])
    _ _ _ _
    (BStep.dataCon (programTheta P b) S2 M2 kCons (Loc.root aL rR) _ 0 sub0
      ⟨[], [], tList, tList, c0, by simp [M2, M1, M0, initM, Loc.root, ρ0, aL, aF1, aF2], rfl, hΘ,
        .nil _, .nil _, rfl⟩)⟩
    rfl (.zero _ _ _ _)

theorem run : MultiStep P.decls P.funs (programTheta P b) [] (initM b c0) P.main
    (programTheta P b) SFin M2 eFin :=
  run_steps.multi

/-- The final store: `MkP` at `R.(Cons,1)[0]`, `Nil` at `R.ε[1]`, `Cons` at
`R.ε[0]`, in that order. -/
theorem final_store :
    SFin = [(⟨⟨rR, [kC1]⟩, 0⟩, kMkP), (⟨⟨rR, []⟩, 1⟩, kNil), (⟨⟨rR, []⟩, 0⟩, kCons)] := rfl

/-- The traversal of the `Nil` at `R.ε[1]`, from `tagNext(c1)`. -/
def vwfNil : VWF decls SFin ρ0 (.mk 1 sub1) tList (.mk 2 sub1) :=
  VWF.data ρ0 1 sub1 tList kNil [] 0 0 (fun _ => .mk 1 sub1) (fun j => j.elim0) (fun j => j.elim0)
    (fun _ => .mk 2 sub1) (sub1_eq ▸ isCursorList 1 1) ⟨1, rfl⟩ inC_Nil rfl rfl rfl
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) rfl (fun k => k.elim0)

/-- The traversal of `List` from the zero cursor at `R.ε` over the final store:
`Cons` at `R.ε[0]`; field 1 is the `MkP` at `R.(Cons,1)[0]`, after which the
cursor is `c1`; field 2 is the `Nil` at `R.ε[1]`. It ends at `⟨2⟩` with
`(Cons,1) ↦ ⟨1⟩`. -/
def vwfResult : VWF decls SFin ρ0 c0 tList (.mk 2 sub1) :=
  VWF.data ρ0 0 sub0 tList kCons [tP, tList] 1 1 (fun i => if i.1 = 0 then c0 else c1)
    (fun _ => .mk 0 none0) (fun _ => .mk 1 none0)
    (fun k => if k.1 = 0 then .mk 1 sub1 else .mk 2 sub1)
    (isCursorList 0 0) ⟨2, rfl⟩ inC_Cons nf_Cons.symm rfl rfl
    (fun j => match j with | ⟨0, _⟩ => by simp [c0, Cursor.proj, sub0])
    (fun j => match j with | ⟨0, _⟩ => vwfMkP SFin ⟨0, rfl⟩)
    (fun j => match j with | ⟨0, _⟩ => rfl) rfl
    (fun k => match k with | ⟨0, _⟩ => vwfNil)

theorem result_reads : Nonempty (VWF decls SFin ρ0 c0 tList (.mk 2 sub1)) := ⟨vwfResult⟩

/-- The traversal reads exactly `R.ε[0]` (`Cons`), `R.(Cons,1)[0]` (`MkP`)
and `R.ε[1]` (`Nil`): the value at `L^R` is `Cons MkP Nil`. -/
theorem result_tags :
    vwfResult.reads = {⟨ρ0, 0⟩, ⟨ρ1, 0⟩, ⟨ρ0, 1⟩} ∧
      Holds SFin ρ0 0 kCons ∧ Holds SFin ρ1 0 kMkP ∧ Holds SFin ρ0 1 kNil := by
  refine ⟨?_, ⟨2, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
  ext a
  simp [vwfResult, vwfMkP, vwfNil, VWF.reads, Set.mem_iUnion, Fin.exists_fin_one, ρ0, ρ1,
    Pos.child, or_assoc]

/-! ### Type safety, instantiated -/

theorem safe_initial : CfgWF P.decls P.funs (programTheta P b) b [] (initM b c0) P.main tList := by
  obtain ⟨A', N', U', ⟨Dp⟩⟩ := hprog
  exact (thm_type_safety hcons hdecl hsb Dp hzero (.refl _ _ _ _)).2.1

theorem safe_final : Theta.Ext (programTheta P b) (programTheta P b) ∧
    CfgWF P.decls P.funs (programTheta P b) b SFin M2 eFin tList ∧ eFin.IsVal := by
  obtain ⟨A', N', U', ⟨Dp⟩⟩ := hprog
  have h := thm_type_safety hcons hdecl hsb Dp hzero run
  exact ⟨h.1, h.2.1, trivial⟩

/-! ### The catalog's claims

Each theorem below states one claim of `mechanization/examples/programs/L15.claims.json` in the
shape `SoCal.Examples.Claim` gives its kind; `SoCal.Examples.Programs.Claims` (generated) checks it
against the claims file. Admission is `admitted` itself. -/

section claims

open SoCal.Exec

/-- Claim `L15.execution`: the run `run_steps` reaches `locval(L^R)` in exactly seven steps; its final
store `SFin` (`final_store`) has these three events, all at `R`, in write order, writes no address
twice, and reads `Cons(MkP, Nil)` (`vwfResult`, `result_reads`): one final configuration. -/
theorem claim_execution : Claim.ExecStepsStore P b 7 3
    [(⟨⟨rR, [⟨kCons, 1⟩]⟩, 0⟩, kMkP), (⟨⟨rR, []⟩, 1⟩, kNil), (⟨⟨rR, []⟩, 0⟩, kCons)]
    (.node kCons [.node kMkP [], .node kNil []]) :=
  ⟨c0, hzero, _, _, _, run_steps, rfl, rfl, by decide, _, vwfResult, rfl⟩

/-- Claim `L15.type-safety`: `thm_type_safety` from the initial configuration (`safe_initial`
and `safe_final` are its instances at the first and last configurations of `run`). -/
theorem claim_type_safety : Claim.TypeSafety P b := Claim.TypeSafety.of_admitted admitted hzero

end claims

end SoCal.Examples.Legal.L15
