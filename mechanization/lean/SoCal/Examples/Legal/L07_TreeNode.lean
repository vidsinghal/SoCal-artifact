/-
L07 (legal source program): the document's running example, one tree node
(the document's example ex-tree-node; Rocq `SoCal/Examples/TreeNode.v`).

Purpose. `Tree = Leaf | Node P Tree Tree` (the formalism document, the running
example): `Node` has one factored field (`P`, stored at `R.(Node,1)`) and two
self-recursive fields (stored after the tag, in the same array `R`). The main
expression writes the payload at the bootstrap family's member
`L^{R.(Node,1)}`, then builds the constructor's chain with all three advancing
letloc forms: `advanceField` past the payload (`L1`), `advanceTags` past the
tag (`L2`, where the left subtree goes), and `after` past the left subtree
(`L3`, where the right subtree goes). It exercises T-LetLoc-Advance-Field,
T-LetLoc-Advance-Tags (ChainRoot and FieldChain of length 2 at
`numFactored + 1 = 2`), T-LetLoc-After, T-DataConstructor for `Leaf` below a
pending descendant family (the `advanceTags` family `L2^{R.(Node,1)}`, which
`Leaf`'s write discharges) and for `Node` at `m = 1, p = 2`; and in the run
D-LetLoc-Advance-Field, D-LetLoc-Advance-Tags and D-LetLoc-After, the last
with a VWF traversal of the written left `Leaf`.

Listing: generated from `mechanization/examples/programs/L07.program.json` on
`mechanization/examples/legal/L07-tree-node.md` (atoms `L` = `aL`, `L1` = `aL1`, `L2` = `aL2`,
`L3` = `aL3`; region `R` = `rR`; variables `p` = `vp`, `l` = `vl`, `r` = `vr`).

Classification: legal source program. Proved: `Admitted P b`; a ten-step run to
`locval(L^R)` with final store
`[(R.(Node,1)[0], MkP), (R.ε[1], Leaf), (R.ε[2], Leaf), (R.ε[0], Node)]`; the
traversal of `Tree` from the zero cursor over that store reads
`Node(MkP, Leaf, Leaf)` back; `thm_type_safety` at the initial and final
configurations.
-/
import SoCal.Examples.CommonSafety
import SoCal.Examples.ClaimShapes
import SoCal.Examples.Programs.L07

namespace SoCal.Examples.Legal.L07

open SoCal SoCal.Examples

def aF1 : Atom := ⟨4⟩
def aF2 : Atom := ⟨5⟩
def aF3 : Atom := ⟨6⟩

/-- The field key `(Node, 1)`. -/
def kN1 : Key := ⟨kNode, 1⟩
def ρ0 : Pos := ⟨rR, []⟩
/-- `R.(Node,1)`. -/
def ρN1 : Pos := ρ0.child kN1
/-- `L^{R.(Node,1)}`. -/
def lN1 : Loc := ⟨aL, ρN1⟩

@[simp] theorem P_decls : P.decls = decls := rfl
@[simp] theorem P_funs : P.funs = [] := rfl
@[simp] theorem P_main : P.main = main := rfl
@[simp] theorem b_R : b.R = rR := rfl
@[simp] theorem b_L : b.L = aL := rfl
@[simp] theorem b_τ : b.τ = tTree := rfl

@[simp] theorem tP_ne_tTree : tP ≠ tTree := by decide
@[simp] theorem tTree_ne_tP : tTree ≠ tP := by decide
@[simp] theorem kNode_ne_kLeaf : kNode ≠ kLeaf := by decide

/-! ### Datatype facts -/

theorem inCtors_iff (τ : Ty) (K : Con) (τs : List Ty) :
    InCtors decls τ K τs ↔ (τ = tP ∧ K = kMkP ∧ τs = []) ∨ (τ = tTree ∧ K = kLeaf ∧ τs = []) ∨
      (τ = tTree ∧ K = kNode ∧ τs = [tP, tTree, tTree]) := by
  simp only [InCtors, decls, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨rfl, h | h⟩) <;> simp_all
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> simp

theorem inC_MkP : InCtors decls tP kMkP [] := (inCtors_iff _ _ _).2 (.inl ⟨rfl, rfl, rfl⟩)
theorem inC_Leaf : InCtors decls tTree kLeaf [] := (inCtors_iff _ _ _).2 (.inr (.inl ⟨rfl, rfl, rfl⟩))
theorem inC_Node : InCtors decls tTree kNode [tP, tTree, tTree] :=
  (inCtors_iff _ _ _).2 (.inr (.inr ⟨rfl, rfl, rfl⟩))

theorem inFac_iff (τ : Ty) (κ : Key) : InFac decls τ κ ↔ τ = tTree ∧ κ = kN1 := by
  constructor
  · rintro ⟨τs, τj, hK, h1, hj, hne⟩
    rw [inCtors_iff] at hK
    rcases hK with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ | ⟨rfl, hK, rfl⟩
    · simp at hj
    · simp at hj
    · refine ⟨rfl, ?_⟩
      rcases κ with ⟨K, j⟩
      simp only at hK h1 hj; subst hK
      rcases j with _ | _ | _ | _ | j
      · omega
      · rfl
      · simp at hj; exact absurd hj.symm hne
      · simp at hj; exact absurd hj.symm hne
      · simp at hj
  · rintro ⟨rfl, rfl⟩
    exact ⟨[tP, tTree, tTree], tP, inC_Node, le_rfl, rfl, by decide⟩

theorem tof_N1_iff (τ' : Ty) : TypeOfField decls kNode 1 τ' ↔ τ' = tP := by
  constructor
  · rintro ⟨τ, τs, hK, -, -, hj⟩
    rw [inCtors_iff] at hK
    rcases hK with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨rfl, -, rfl⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · simp at hj; exact hj.symm
  · rintro rfl
    refine ⟨tTree, [tP, tTree, tTree], inC_Node, ?_, le_rfl, rfl⟩
    intro τ₂ τs₂ h
    rw [inCtors_iff] at h
    rcases h with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨rfl, -, rfl⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact ⟨rfl, rfl⟩

theorem tof_N1 : TypeOfField decls kNode 1 tP := (tof_N1_iff _).2 rfl

theorem pathOf_P (π : Path) : PathOf decls tP π ↔ π = [] := by
  constructor
  · rintro (_ | ⟨_, _, _, _, h, _, _⟩)
    · rfl
    · exact absurd ((inFac_iff _ _).1 h).1 (by decide)
  · rintro rfl; exact .nil _

theorem pathOf_iff (τ : Ty) (π : Path) : PathOf decls τ π ↔ π = [] ∨ (τ = tTree ∧ π = [kN1]) := by
  constructor
  · rintro (_ | ⟨_, τj, κ, π, h, hty, hp⟩)
    · exact .inl rfl
    · obtain ⟨rfl, rfl⟩ := (inFac_iff _ _).1 h
      obtain rfl := (tof_N1_iff _).1 hty
      obtain rfl := (pathOf_P _).1 hp
      exact .inr ⟨rfl, rfl⟩
  · rintro (rfl | ⟨rfl, rfl⟩)
    · exact .nil _
    · exact .cons _ _ _ _ ((inFac_iff _ _).2 ⟨rfl, rfl⟩) tof_N1 (.nil _)

theorem typeAt_iff (τ : Ty) (π : Path) (τ' : Ty) :
    TypeAt decls τ π τ' ↔ (π = [] ∧ τ' = τ) ∨ (τ = tTree ∧ π = [kN1] ∧ τ' = tP) := by
  constructor
  · rintro (_ | ⟨_, τj, _, κ, π, h, hty, hp⟩)
    · exact .inl ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := (inFac_iff _ _).1 h
      obtain rfl := (tof_N1_iff _).1 hty
      rcases hp with _ | ⟨_, _, _, _, _, h', _, _⟩
      · exact .inr ⟨rfl, rfl, rfl⟩
      · exact absurd ((inFac_iff _ _).1 h').1 (by decide)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact .nil _
    · exact .cons _ _ _ _ _ ((inFac_iff _ _).2 ⟨rfl, rfl⟩) tof_N1 (.nil _)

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
        · exact ⟨⟨tP, [(kMkP, [])]⟩, by simp [decls], rfl⟩
        · exact ⟨⟨tTree, [(kLeaf, []), (kNode, [tP, tTree, tTree])]⟩, by simp [decls], rfl⟩
  ordered := by
    intro d hd K τs hK
    simp [decls] at hd
    rcases hd with rfl | rfl
    · simp at hK; obtain ⟨-, rfl⟩ := hK
      exact ⟨0, le_rfl, fun j hj => absurd hj (Nat.not_lt_zero _), fun j _ h => absurd h (by simp)⟩
    · simp at hK
      rcases hK with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact ⟨0, le_rfl, fun j hj => absurd hj (Nat.not_lt_zero _), fun j _ h => absurd h (by simp)⟩
      · refine ⟨1, by simp, ?_, ?_⟩
        · intro j hj h; obtain rfl : j = 0 := by omega
          simp [tP, tTree]
        · intro j hj h
          rcases j with _ | _ | _ | j
          · omega
          · rfl
          · rfl
          · simp at h; omega
  acyclic := by
    intro τ h
    have hP : ∀ a c, Packs decls a c → a = tTree ∧ c = tP := by
      rintro a c ⟨K, τs, hK, hc, hne⟩
      rw [inCtors_iff] at hK
      rcases hK with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨rfl, -, rfl⟩
      · simp at hc
      · simp at hc
      · simp at hc
        rcases hc with rfl | rfl
        · exact ⟨rfl, rfl⟩
        · exact absurd rfl hne
    have hP' : ∀ a c, Relation.TransGen (Packs decls) a c → c = tP := by
      intro a c h
      induction h with
      | single h => exact (hP _ _ h).2
      | tail _ h _ => exact (hP _ _ h).2
    have hP'' : ∀ a c, Relation.TransGen (Packs decls) a c → a = tTree := by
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
@[simp] theorem nf_Leaf : numFactored [] tTree = 0 := rfl
@[simp] theorem nf_Node : numFactored [tP, tTree, tTree] tTree = 1 := by decide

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
  · exact ⟨⟨tTree, [(kLeaf, []), (kNode, [tP, tTree, tTree])]⟩, by simp [P, decls], rfl⟩

theorem hsb : SinglyBound P.main P.funs b.L b.R := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro ab hab
    simp [P, main, Expr.atomBinders] at hab
    rcases hab with rfl | rfl | rfl <;> decide
  · intro rb hrb; simp [P, main, Expr.regionBinders] at hrb
  · intro i hi; simp [P] at hi

theorem hΘ : programTheta P b rR = some tTree := programTheta_boot hcons

theorem theta_iff {R : Region} {τ : Ty} : programTheta P b R = some τ ↔ R = rR ∧ τ = tTree := by
  constructor
  · intro h
    have := brel_of_programTheta h
    simpa [BRel, P, main, b, Expr.letregions] using this
  · rintro ⟨rfl, rfl⟩; exact hΘ

theorem regPath_iff {R : Region} {π : Path} :
    RegPath decls (programTheta P b) R π ↔ R = rR ∧ (π = [] ∨ π = [kN1]) := by
  simp [RegPath, theta_iff, pathOf_iff]

theorem inDesc_iff {R : Region} {π π' : Path} :
    InDesc decls (programTheta P b) R π π' ↔
      R = rR ∧ ((π = [] ∧ (π' = [] ∨ π' = [kN1])) ∨ (π = [kN1] ∧ π' = [kN1])) := by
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
    · exact ⟨tTree, tTree, [], hΘ, .nil _, .nil _, rfl⟩
    · exact ⟨tTree, tTree, [kN1], hΘ, .nil _, (pathOf_iff _ _).2 (.inr ⟨rfl, rfl⟩), rfl⟩
    · exact ⟨tTree, tP, [], hΘ, (typeAt_iff _ _ _).2 (.inr ⟨rfl, rfl, rfl⟩), .nil _, rfl⟩

theorem typeAt_N1 : TypeAt decls tTree [kN1] tP := (typeAt_iff _ _ _).2 (.inr ⟨rfl, rfl, rfl⟩)

/-! ### Cursors -/

/-- The empty cursor at index `i` (a cursor of `P`). -/
def cz (i : ℕ) : Cursor := .mk i fun _ => none

/-- A cursor of `Tree`: root index `i`, sub-cursor `g` at `(Node,1)`. -/
def cT (i : ℕ) (g : Cursor) : Cursor := .mk i (Function.update (fun _ => none) kN1 (some g))

/-- The zero cursor of `Tree`. -/
def c0 : Cursor := cT 0 (cz 0)

theorem isCursor_P (i : ℕ) : IsCursor decls tP (cz i) :=
  .mk _ _ _ (fun _ => tP) (fun κ => by simp [inFac_iff]) (by simp) (by simp)

theorem isCursor_T (i : ℕ) (g : Cursor) (hg : IsCursor decls tP g) : IsCursor decls tTree (cT i g) := by
  refine .mk _ _ _ (fun _ => tP) (fun κ => ?_) (fun κ c' h => ?_) (fun κ c' h => ?_)
  · by_cases h : κ = kN1 <;> simp [h, inFac_iff]
  · by_cases h' : κ = kN1
    · subst h'; exact tof_N1
    · simp [h'] at h
  · by_cases h' : κ = kN1
    · subst h'; simp at h; subst h; exact hg
    · simp [h'] at h

theorem replace_cT (i : ℕ) (g g' : Cursor) : (cT i g).replace kN1 g' = cT i g' := by
  simp [cT, Cursor.replace]

theorem hzero : IsZeroCursor P.decls b.τ c0 := by
  refine .mk _ _ (fun _ => tP) (fun κ => ?_) (fun κ c' h => ?_) (fun κ c' h => ?_)
  · by_cases h : κ = kN1 <;> simp [h, inFac_iff]
  · by_cases h' : κ = kN1
    · subst h'; exact tof_N1
    · simp [h'] at h
  · by_cases h' : κ = kN1
    · subst h'; simp at h; subst h
      exact .mk _ _ (fun _ => tP) (fun κ => by simp [inFac_iff]) (by simp) (by simp)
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

/-- The factored chain `L₀ = L, L₁ = L1`. -/
def fch (j : ℕ) : Atom := if j = 0 then aL else aL1
/-- The self-recursive chain `L'₀ = L2, L'₁ = L3`. -/
def sch (t : ℕ) : Atom := if t = 0 then aL2 else aL3

local macro "wsimp" : tactic => `(tactic| simp [ρ0, ρN1, lN1, kN1, Pos.child, Pos.extend, Loc.root,
  rootFamily, bootA, constFam, famDescUpdate, famUpdate, AEnv.set, Function.update_apply,
  InFieldLinks, LocExpr.IsAdvField, aL, aL1, aL2, aL3, rR, kNode, kLeaf, kMkP, Loc.mk.injEq,
  Pos.mk.injEq, AtomFreshEnvs, TEnv.atoms, LocSet.atoms, CEnv.atoms, locAtoms, LocExpr.locs, AObs,
  regPath_iff, inDesc_iff, theta_iff, pathOf_iff, typeAt_iff, Key.mk.injEq, vp, vl, vr, fch, sch])

attribute [local simp] hΘ

/-- Freshness of an atom for a map `Γ` or `C` built by updates. -/
local macro "mtac" : tactic => `(tactic| (
  rintro ⟨x, t, h, he⟩
  simp only [Function.update_apply] at h
  (try split_ifs at h) <;> cases h <;> (try subst_vars) <;>
    simp [Loc.root, locAtoms, LocExpr.locs, lN1, aL, aL1, aL2, aL3] at he))

theorem hprog : ∃ A' N' U', Nonempty
    (ProgType (programTheta P b) P b.R b.L A' N' U' ⟨tTree, Loc.root aL rR⟩) := by
  refine ⟨_, _, _, ⟨ProgType.tProg _ _ _ _ tTree wfDecl (fun i => absurd i.2 (by simp))
    List.nodup_nil ⟨by simp, by simp [main, Expr.locvals, Val.locvals]⟩ hΘ
    (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vp tP lN1 _ _ _
      -- MkP at L^{R.(Node,1)}
      (HasType.tData _ _ _ _ _ _ kMkP aL ρN1 [] tP tTree [] (fun _ => aL) (fun _ => aL)
        (constFam P.decls (programTheta P b) rR aL)
        inC_MkP hΘ typeAt_N1 rfl rfl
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
      -- letloc L1^R = advanceField L^R (Node,1) beyond P@L^{R.(Node,1)}
      (HasType.tAdvField _ _ _ _ _ _ _ _ _ aL1 aL aL ρ0 kNode 1 tP _ _ _
        (by wsimp) (by wsimp) (by wsimp) (by wsimp) tof_N1
        ⟨le_rfl, rfl, fun _ => aL, rfl, rfl, fun k h1 h2 => absurd h2 (by omega)⟩
        ?hfresh1 ?hN1 (by wsimp) (Function.update_self _ _ _)
      -- letloc L2^R = advanceTags L1^R for Node
      (HasType.tAdvTags _ _ _ _ _ _ _ _ _ aL2 aL1 aL ρ0 kNode tTree tTree [tP, tTree, tTree] _ _ _
        (by wsimp) (by wsimp) hΘ (.nil _) inC_Node (by simp)
        ⟨rfl, by wsimp, 1, fch, rfl, rfl, fun i h1 h2 => by
          obtain rfl : i = 1 := by omega
          exact ⟨kNode, 1, ⟨tP, ⟨aL, ρ0.child ⟨kNode, 1⟩⟩⟩, by wsimp⟩⟩
        ⟨by simp, rfl, fch, rfl, by simp [fch], fun k h1 h2 => by
          obtain rfl : k = 1 := by simp at h2; omega
          exact ⟨tP, tof_N1, by wsimp⟩⟩
        (fun κ π' h Lx hLx => by
          exfalso
          rcases (pathOf_iff _ _).1 h with h | ⟨-, h⟩
          · simp at h
          · simp at h; obtain ⟨rfl, rfl⟩ := h; revert hLx; wsimp)
        ?hfresh2 ?hN2 (by wsimp) (Function.update_self _ _ _)
      (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vl tTree ⟨aL2, ρ0⟩ _ _ _
        -- Leaf at L2^R
        (HasType.tData _ _ _ _ _ _ kLeaf aL2 ρ0 [] tTree tTree [] (fun _ => aL2) (fun _ => aL2) _
          inC_Leaf hΘ (.nil _) rfl rfl
          (fun j h1 h2 => absurd h2 (by simp; omega))
          (fun h => absurd h (by simp))
          (fun k h1 h2 => absurd h2 (by simp; omega))
          (by wsimp) (by wsimp)
          (fun j h1 h2 => absurd h2 (by simp; omega))
          (fun π' h hne Lx hLx => by
            rcases (pathOf_iff _ _).1 h with h | ⟨-, rfl⟩
            · exact absurd h hne
            · refine ⟨?_, kN1, [], rfl, by simp [kN1]⟩
              revert hLx; wsimp)
          ⟨fun h => absurd h (by simp), fun _ => ⟨by wsimp, by wsimp⟩⟩
          (fun j h1 h2 => absurd h2 (by simp; omega))
          (fun t ht => absurd ht (by simp))
          (Function.update_self _ _ _)
          (fun j => absurd j.2 (by simp))
          (fun t => absurd t.2 (by simp)))
      -- letloc L3^R = after Tree@L2^R
      (HasType.tAfter _ _ _ _ _ _ _ _ _ aL3 aL2 ρ0 tTree tTree _ _ _
        (by wsimp) (by wsimp) hΘ (.nil _) (by wsimp) (by wsimp)
        (fun h => absurd rfl h)
        (fun πc h hne l hl heq => by
          rcases (pathOf_iff _ _).1 h with h | ⟨-, rfl⟩
          · exact hne h
          · obtain ⟨a, r, p⟩ := l
            revert hl heq; wsimp; intro h1 h2 h3 h4 h5; subst h4 h5; simp_all)
        ?hfresh3 ?hN3 (by wsimp) (Function.update_self _ _ _)
      (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vr tTree ⟨aL3, ρ0⟩ _ _ _
        -- Leaf at L3^R
        (HasType.tData _ _ _ _ _ _ kLeaf aL3 ρ0 [] tTree tTree [] (fun _ => aL3) (fun _ => aL3) _
          inC_Leaf hΘ (.nil _) rfl rfl
          (fun j h1 h2 => absurd h2 (by simp; omega))
          (fun h => absurd h (by simp))
          (fun k h1 h2 => absurd h2 (by simp; omega))
          (by wsimp) (by wsimp)
          (fun j h1 h2 => absurd h2 (by simp; omega))
          (fun π' h hne Lx hLx => by
            rcases (pathOf_iff _ _).1 h with h | ⟨-, rfl⟩
            · exact absurd h hne
            · refine ⟨?_, kN1, [], rfl, by simp [kN1]⟩
              revert hLx; wsimp)
          ⟨fun h => absurd h (by simp), fun _ => ⟨by wsimp, by wsimp⟩⟩
          (fun j h1 h2 => absurd h2 (by simp; omega))
          (fun t ht => absurd ht (by simp))
          (Function.update_self _ _ _)
          (fun j => absurd j.2 (by simp))
          (fun t => absurd t.2 (by simp)))
        -- Node at L^R
        (HasType.tData _ _ _ _ _ _ kNode aL ρ0 [.var vp, .var vl, .var vr] tTree tTree
          [tP, tTree, tTree] fch sch _
          inC_Node hΘ (.nil _) rfl rfl
          (fun j h1 h2 τj hτj => by
            obtain rfl : j = 1 := by simp at h2; omega
            simp at hτj; subst hτj; wsimp)
          (fun _ => by wsimp)
          (fun k h1 h2 => by
            obtain rfl : k = 1 := by simp at h2; omega
            wsimp)
          (by wsimp) (by wsimp)
          (fun j h1 h2 => by
            obtain rfl : j = 1 := by simp at h2; omega
            wsimp)
          (fun π' h hne Lx hLx => by
            rcases (pathOf_iff _ _).1 h with h | ⟨-, rfl⟩
            · exact absurd h hne
            · exfalso; revert hLx; wsimp)
          ⟨fun _ => by wsimp, fun h => absurd h (by simp)⟩
          (fun j h1 h2 => by
            obtain rfl : j = 1 := by simp at h2; omega
            wsimp)
          (fun t ht => by
            simp at ht
            rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> wsimp)
          (Function.update_self _ _ _)
          (fun j => match j with
            | ⟨0, _⟩ => HasType.tVar _ _ _ _ _ _ vp tP tTree lN1 (by wsimp) (by wsimp)
                hΘ typeAt_N1)
          (fun t => match t with
            | ⟨0, _⟩ => HasType.tVar _ _ _ _ _ _ vl tTree tTree ⟨aL2, ρ0⟩ (by wsimp) (by wsimp)
                hΘ (.nil _)
            | ⟨1, _⟩ => HasType.tVar _ _ _ _ _ _ vr tTree tTree ⟨aL3, ρ0⟩ (by wsimp) (by wsimp)
                hΘ (.nil _)))))))))
    ?hdisch ?hroot⟩⟩
  case hfresh1 =>
    refine ⟨?_, by wsimp, ?_, ?_, ?_, by wsimp⟩
    · mtac
    · mtac
    · exact aenv_set_atoms (S := {aL}) (bootA_atoms (by decide))
        (famIn_desc (famIn_const rfl) rfl) (by simp [aL, aL1])
    · wsimp; intro x h1; simp [h1]
  case hN1 => wsimp; exact ⟨1, le_rfl, le_rfl, by decide⟩
  case hfresh2 =>
    refine ⟨?_, by wsimp, ?_, ?_, ?_, by wsimp⟩
    · mtac
    · mtac
    · exact aenv_set_atoms (S := {aL, aL1}) (aenv_set_atoms (S := {aL}) (bootA_atoms (by decide))
        (famIn_desc (famIn_const rfl) rfl) (by simp [aL, aL2]))
        (famIn_upd (famIn_desc (famIn_const (by simp)) (by simp)) (by simp)) (by simp [aL, aL1, aL2])
    · wsimp; intro x h1; simp [h1]
  case hN2 => wsimp
  case hfresh3 =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · mtac
    · wsimp
    · mtac
    · exact aenv_set_atoms (S := {aL, aL1, aL2}) (aenv_set_atoms (S := {aL, aL1, aL2})
        (aenv_set_atoms (S := {aL, aL1}) (aenv_set_atoms (S := {aL}) (bootA_atoms (by decide))
        (famIn_desc (famIn_const rfl) rfl) (by simp [aL, aL3]))
        (famIn_upd (famIn_desc (famIn_const (by simp)) (by simp)) (by simp)) (by simp [aL, aL1, aL3]))
        (famIn_desc (famIn_upd (famIn_desc (famIn_const (by simp)) (by simp)) (by simp)) (by simp))
        (by simp [aL, aL1, aL2, aL3]))
        (famIn_desc (famIn_desc (famIn_upd (famIn_desc (famIn_const (by simp)) (by simp)) (by simp))
          (by simp)) (by simp)) (by simp [aL, aL1, aL2, aL3])
    · wsimp; rintro ⟨a, r, p⟩ h1 h2 h3 h4; simp at h1 ⊢; rcases h1 with (h1 | ⟨h1, -⟩) | ⟨h1, -⟩ <;> simp_all
    · wsimp
  case hN3 => wsimp
  case hdisch => ext ⟨a, r, p⟩; wsimp; intro h1 h2 h3; subst h1 h2; rcases h3 with rfl | rfl <;> simp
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

/-- The initial location map `{L^R ↦ c₀}`. -/
def M0 : MEnv := initM b c0
/-- After D-LetLoc-Advance-Field, fresh `F1`: `F1^R ↦ c₀[(Node,1) := ⟨1⟩]`. -/
def M1 : MEnv := Function.update M0 ⟨aF1, ρ0⟩ (some (c0.replace kN1 (cz 1)))
/-- After D-LetLoc-Advance-Tags, fresh `F2`: `F2^R ↦ ⟨1⟩, (Node,1) ↦ ⟨1⟩`. -/
def M2 : MEnv := Function.update M1 ⟨aF2, ρ0⟩ (some (cT 0 (cz 1)).tagNext)
/-- After D-LetLoc-After, fresh `F3`: `F3^R ↦ ⟨2⟩, (Node,1) ↦ ⟨1⟩`. -/
def M3 : MEnv := Function.update M2 ⟨aF3, ρ0⟩ (some (cT 2 (cz 1)))

/-- The store after the payload and the left `Leaf`. -/
def S2 : Store := [(⟨ρN1, 0⟩, kMkP), (⟨ρ0, 1⟩, kLeaf)]
/-- The final store. -/
def SFin : Store := [(⟨ρN1, 0⟩, kMkP), (⟨ρ0, 1⟩, kLeaf), (⟨ρ0, 2⟩, kLeaf), (⟨ρ0, 0⟩, kNode)]
def eFin : Expr := .val (.locval ⟨aL, ρ0⟩)

/-- The traversal of a written payload `MkP` at `ρ`, from `⟨0⟩` to `⟨1⟩`. -/
def vwfP (S : Store) (ρ : Pos) (h : Holds S ρ 0 kMkP) : VWF decls S ρ (cz 0) tP (cz 1) :=
  VWF.data ρ 0 (fun _ => none) tP kMkP [] 0 0 (fun _ => cz 0) (fun j => j.elim0)
    (fun j => j.elim0) (fun _ => cz 1) (isCursor_P 0) h inC_MkP rfl rfl rfl (fun j => j.elim0)
    (fun j => j.elim0) (fun j => j.elim0) rfl (fun k => k.elim0)

/-- The traversal of a written `Leaf` at `R.ε[i]`: it reads the tag and ends one
index further. -/
def vwfLeaf (S : Store) (i : ℕ) (g : Cursor) (hg : IsCursor decls tP g) (h : Holds S ρ0 i kLeaf) :
    VWF decls S ρ0 (cT i g) tTree (cT (i + 1) g) :=
  VWF.data ρ0 i _ tTree kLeaf [] 0 0 (fun _ => cT i g) (fun j => j.elim0)
    (fun j => j.elim0) (fun _ => cT (i + 1) g) (isCursor_T i g hg) h inC_Leaf rfl rfl rfl
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) rfl (fun k => k.elim0)

theorem proj_c0 : c0.proj [kN1] = some (cz 0) := by simp [c0, cT, Cursor.proj]

theorem M0_root : M0 ⟨aL, ρ0⟩ = some c0 := by simp [M0, initM, Loc.root, ρ0]
theorem M1_root : M1 ⟨aL, ρ0⟩ = some c0 := by
  rw [M1, Function.update_of_ne (by simp [aL, aF1])]; exact M0_root
theorem M1_F1 : M1 ⟨aF1, ρ0⟩ = some (cT 0 (cz 1)) := by simp [M1, c0, replace_cT]
theorem M2_root : M2 ⟨aL, ρ0⟩ = some c0 := by
  rw [M2, Function.update_of_ne (by simp [aL, aF2])]; exact M1_root
theorem M2_F2 : M2 ⟨aF2, ρ0⟩ = some (cT 1 (cz 1)) := by simp [M2]; rfl
theorem M3_root : M3 ⟨aL, ρ0⟩ = some c0 := by
  rw [M3, Function.update_of_ne (by simp [aL, aF3])]; exact M2_root
theorem M3_F3 : M3 ⟨aF3, ρ0⟩ = some (cT 2 (cz 1)) := by simp [M3]

theorem notin_M0_atoms {a : Atom} (ha : a ≠ aL) : a ∉ M0.atoms := by
  rintro ⟨l, hl, he⟩
  by_cases h : l = Loc.root aL rR
  · subst h; exact ha he.symm
  · simp [M0, initM, Function.update_of_ne h] at hl

theorem notin_M_upd {M : MEnv} {l : Loc} {c : Option Cursor} {a : Atom} (hM : a ∉ M.atoms)
    (ha : a ≠ l.atom) : a ∉ MEnv.atoms (Function.update M l c) := by
  rintro ⟨l', hl, he⟩
  by_cases h : l' = l
  · subst h; exact ha he.symm
  · rw [Function.update_of_ne h] at hl; exact hM ⟨l', hl, he⟩

theorem run : MultiStep P.decls P.funs (programTheta P b) [] (initM b c0) P.main
    (programTheta P b) SFin M3 eFin := by
  -- 1. D-DataConstructor `MkP` at `L^{R.(Node,1)}`, under `let p`
  refine ms_cons ⟨Step.ctx (.letC vp ⟨tP, lN1⟩ .hole _) _ _ _ (.datacon kMkP lN1 []) _ _ _ _
    (BStep.dataCon (programTheta P b) [] M0 kMkP lN1 [] 0 (fun _ => none)
      ⟨[], [kN1], tTree, tTree, c0, M0_root, rfl, hΘ, .nil _,
        (pathOf_iff _ _).2 (.inr ⟨rfl, rfl⟩), proj_c0⟩)⟩ rfl ?_
  -- 2. D-Let-Val for `p`
  refine ms_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))⟩
    (e₁' := .letloc ⟨aL1, ρ0⟩ (.advField ⟨aL, ρ0⟩ kNode 1 ⟨tP, ⟨aL, ρ0.child ⟨kNode, 1⟩⟩⟩)
      (.letloc ⟨aL2, ρ0⟩ (.advTags ⟨aL1, ρ0⟩ kNode)
        (.letE vl ⟨tTree, ⟨aL2, ρ0⟩⟩ (.datacon kLeaf ⟨aL2, ρ0⟩ [])
          (.letloc ⟨aL3, ρ0⟩ (.after ⟨tTree, ⟨aL2, ρ0⟩⟩)
            (.letE vr ⟨tTree, ⟨aL3, ρ0⟩⟩ (.datacon kLeaf ⟨aL3, ρ0⟩ [])
              (.datacon kNode ⟨aL, ρ0⟩ [.locval lN1, .var vl, .var vr]))))))
    (by simp [Ctx.fill, Expr.subst1, Expr.substV, Val.substV, vecSubst, dropVars, rangeVars,
      Expr.freeVars, Val.vars, renameBinders, overlay, vp, vl, vr, ρ0, Pos.child]) ?_
  -- 3. D-LetLoc-Advance-Field for `L1`, fresh `F1`: traverse the `MkP` at `R.(Node,1)`
  refine ms_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _
    (BStep.letLocField (hwo := by decide) (programTheta P b) _ M0 aL1 aL aL ρ0 kNode 1 tP _ aF1 c0 (cz 0) (cz 1)
      ⟨[], [], tTree, tTree, c0, M0_root, rfl, hΘ, .nil _, .nil _, rfl⟩ proj_c0
      (vwfP _ _ ⟨0, rfl⟩) ⟨notin_M0_atoms (by decide), by decide, by simp [funsAtoms]⟩ (by open_atom))⟩
    (e₁' := .letloc ⟨aL2, ρ0⟩ (.advTags ⟨aF1, ρ0⟩ kNode)
        (.letE vl ⟨tTree, ⟨aL2, ρ0⟩⟩ (.datacon kLeaf ⟨aL2, ρ0⟩ [])
          (.letloc ⟨aL3, ρ0⟩ (.after ⟨tTree, ⟨aL2, ρ0⟩⟩)
            (.letE vr ⟨tTree, ⟨aL3, ρ0⟩⟩ (.datacon kLeaf ⟨aL3, ρ0⟩ [])
              (.datacon kNode ⟨aL, ρ0⟩ [.locval lN1, .var vl, .var vr])))))
    (by simp [Ctx.fill, AtomRen.expr, Expr.mapLocs, AtomRen.loc, Loc.mapAtom, Atom.rename,
      Val.mapLocs, LocExpr.mapLocs, LTy.mapLoc, lN1, aL, aL1, aL2, aL3, aF1]) ?_
  -- 4. D-LetLoc-Advance-Tags for `L2` from `F1^R`, fresh `F2`
  refine ms_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _
    (BStep.letLocTags (programTheta P b) _ M1 aL2 aF1 ρ0 kNode _ aF2 (cT 0 (cz 1))
      ⟨[], [], tTree, tTree, _, M1_F1, rfl, hΘ, .nil _, .nil _, rfl⟩
      ⟨notin_M_upd (notin_M0_atoms (by decide)) (by decide), by decide, by simp [funsAtoms]⟩ (by open_atom))⟩
    (e₁' := .letE vl ⟨tTree, ⟨aF2, ρ0⟩⟩ (.datacon kLeaf ⟨aF2, ρ0⟩ [])
          (.letloc ⟨aL3, ρ0⟩ (.after ⟨tTree, ⟨aF2, ρ0⟩⟩)
            (.letE vr ⟨tTree, ⟨aL3, ρ0⟩⟩ (.datacon kLeaf ⟨aL3, ρ0⟩ [])
              (.datacon kNode ⟨aL, ρ0⟩ [.locval lN1, .var vl, .var vr]))))
    (by simp [Ctx.fill, AtomRen.expr, Expr.mapLocs, AtomRen.loc, Loc.mapAtom, Atom.rename,
      Val.mapLocs, LocExpr.mapLocs, LTy.mapLoc, lN1, aL, aL2, aL3, aF2]) ?_
  -- 5. D-DataConstructor `Leaf` at `F2^R` (index 1), under `let l`
  refine ms_cons ⟨Step.ctx (.letC vl ⟨tTree, ⟨aF2, ρ0⟩⟩ .hole _) _ _ _
    (.datacon kLeaf ⟨aF2, ρ0⟩ []) _ _ _ _
    (BStep.dataCon (programTheta P b) _ M2 kLeaf ⟨aF2, ρ0⟩ [] 1 _
      ⟨[], [], tTree, tTree, _, M2_F2, rfl, hΘ, .nil _, .nil _, rfl⟩)⟩ rfl ?_
  -- 6. D-Let-Val for `l`
  refine ms_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))⟩
    (e₁' := .letloc ⟨aL3, ρ0⟩ (.after ⟨tTree, ⟨aF2, ρ0⟩⟩)
            (.letE vr ⟨tTree, ⟨aL3, ρ0⟩⟩ (.datacon kLeaf ⟨aL3, ρ0⟩ [])
              (.datacon kNode ⟨aL, ρ0⟩ [.locval lN1, .locval ⟨aF2, ρ0⟩, .var vr])))
    (by simp [Ctx.fill, Expr.subst1, Expr.substV, Val.substV, vecSubst, dropVars, rangeVars,
      Expr.freeVars, Val.vars, renameBinders, overlay, vl, vr]) ?_
  -- 7. D-LetLoc-After for `L3` from `F2^R`, fresh `F3`: traverse the left `Leaf`
  refine ms_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _
    (BStep.letLocAfter (hwo := by decide) (programTheta P b) _ M2 aL3 aF2 ρ0 tTree _ aF3 (cT 1 (cz 1)) (cT 2 (cz 1))
      ⟨[], [], tTree, tTree, _, M2_F2, rfl, hΘ, .nil _, .nil _, rfl⟩
      (vwfLeaf _ 1 (cz 1) (isCursor_P 1) ⟨1, rfl⟩)
      ⟨notin_M_upd (notin_M_upd (notin_M0_atoms (by decide)) (by decide)) (by decide), by decide,
        by simp [funsAtoms]⟩ (by open_atom))⟩
    (e₁' := .letE vr ⟨tTree, ⟨aF3, ρ0⟩⟩ (.datacon kLeaf ⟨aF3, ρ0⟩ [])
              (.datacon kNode ⟨aL, ρ0⟩ [.locval lN1, .locval ⟨aF2, ρ0⟩, .var vr]))
    (by simp [Ctx.fill, AtomRen.expr, Expr.mapLocs, AtomRen.loc, Loc.mapAtom, Atom.rename,
      Val.mapLocs, LTy.mapLoc, lN1, aL, aF2, aL3, aF3]) ?_
  -- 8. D-DataConstructor `Leaf` at `F3^R` (index 2), under `let r`
  refine ms_cons ⟨Step.ctx (.letC vr ⟨tTree, ⟨aF3, ρ0⟩⟩ .hole _) _ _ _
    (.datacon kLeaf ⟨aF3, ρ0⟩ []) _ _ _ _
    (BStep.dataCon (programTheta P b) _ M3 kLeaf ⟨aF3, ρ0⟩ [] 2 _
      ⟨[], [], tTree, tTree, _, M3_F3, rfl, hΘ, .nil _, .nil _, rfl⟩)⟩ rfl ?_
  -- 9. D-Let-Val for `r`
  refine ms_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))⟩
    (e₁' := .datacon kNode ⟨aL, ρ0⟩ [.locval lN1, .locval ⟨aF2, ρ0⟩, .locval ⟨aF3, ρ0⟩])
    (by simp [Ctx.fill, Expr.subst1, Expr.substV, Val.substV, vecSubst, vr]) ?_
  -- 10. D-DataConstructor `Node` at `L^R` (index 0)
  exact ms_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _
    (BStep.dataCon (programTheta P b) _ M3 kNode ⟨aL, ρ0⟩ _ 0 _
      ⟨[], [], tTree, tTree, c0, M3_root, rfl, hΘ, .nil _, .nil _, rfl⟩)⟩
    rfl (.refl _ _ _ _)

/-- The final store: the payload at `R.(Node,1)[0]`, the two leaves after the
tag at `R.ε[1]` and `R.ε[2]`, and the `Node` tag at `R.ε[0]`, in write order. -/
theorem final_store : SFin =
    [(⟨⟨rR, [⟨kNode, 1⟩]⟩, 0⟩, kMkP), (⟨⟨rR, []⟩, 1⟩, kLeaf), (⟨⟨rR, []⟩, 2⟩, kLeaf),
      (⟨⟨rR, []⟩, 0⟩, kNode)] := rfl

/-- The traversal of `Tree` from the zero cursor at `R.ε` over the final store:
`Node` at `R.ε[0]`; its factored field `MkP` at `R.(Node,1)[0]`; its two
self-recursive fields, `Leaf` at `R.ε[1]` and `Leaf` at `R.ε[2]`. It ends at
`⟨3⟩` with `(Node,1) ↦ ⟨1⟩`. -/
def vwfResult : VWF decls SFin ρ0 c0 tTree (cT 3 (cz 1)) :=
  VWF.data ρ0 0 _ tTree kNode [tP, tTree, tTree] 1 2
    (fun j => if j.1 = 0 then c0 else cT 0 (cz 1)) (fun _ => cz 0) (fun _ => cz 1)
    (fun k => cT (k.1 + 1) (cz 1)) (isCursor_T 0 _ (isCursor_P 0))
    ⟨3, rfl⟩ inC_Node (by simp) rfl rfl
    (fun j => match j with | ⟨0, _⟩ => proj_c0)
    (fun j => match j with | ⟨0, _⟩ => vwfP SFin _ ⟨0, rfl⟩)
    (fun j => match j with | ⟨0, _⟩ => (replace_cT 0 (cz 0) (cz 1)).symm) rfl
    (fun k => match k with
      | ⟨0, _⟩ => vwfLeaf SFin 1 (cz 1) (isCursor_P 1) ⟨1, rfl⟩
      | ⟨1, _⟩ => vwfLeaf SFin 2 (cz 1) (isCursor_P 1) ⟨2, rfl⟩)

theorem result_reads : Nonempty (VWF decls SFin ρ0 c0 tTree (cT 3 (cz 1))) := ⟨vwfResult⟩

/-- The traversal reads exactly `R.ε[0]` (`Node`), `R.(Node,1)[0]` (`MkP`),
`R.ε[1]` and `R.ε[2]` (both `Leaf`): the value `Node(MkP, Leaf, Leaf)`. -/
theorem result_tags : vwfResult.reads = {⟨ρ0, 0⟩, ⟨ρN1, 0⟩, ⟨ρ0, 1⟩, ⟨ρ0, 2⟩} ∧
    Holds SFin ρ0 0 kNode ∧ Holds SFin ρN1 0 kMkP ∧ Holds SFin ρ0 1 kLeaf ∧
      Holds SFin ρ0 2 kLeaf := by
  refine ⟨?_, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩⟩
  ext a
  simp only [vwfResult, vwfP, vwfLeaf, VWF.reads]
  simp [Fin.exists_fin_two, Fin.exists_fin_one]
  simp [VWF.reads]
  rw [or_assoc]; rfl

/-! ### Type safety, instantiated -/

theorem safe_initial : CfgWF P.decls P.funs (programTheta P b) b [] (initM b c0) P.main tTree := by
  obtain ⟨A', N', U', ⟨Dp⟩⟩ := hprog
  exact (thm_type_safety hcons hdecl hsb Dp hzero (.refl _ _ _ _)).2.1

theorem safe_final : Theta.Ext (programTheta P b) (programTheta P b) ∧
    CfgWF P.decls P.funs (programTheta P b) b SFin M3 eFin tTree ∧ eFin.IsVal := by
  obtain ⟨A', N', U', ⟨Dp⟩⟩ := hprog
  have h := thm_type_safety hcons hdecl hsb Dp hzero run
  exact ⟨h.1, h.2.1, trivial⟩

/-! ### The catalog's claims

Each theorem below states one claim of `mechanization/examples/programs/L07.claims.json` in the
shape `SoCal.Examples.Claim` gives its kind; `SoCal.Examples.Programs.Claims` (generated) checks it
against the claims file. Admission is `admitted` itself. -/

section claims

open SoCal.Exec

/-- Claim `L07.execution`: the run `run` reaches `locval(L^R)`; its final store `SFin`
(`final_store`) has these events at `R`, in write order, and reads `Node(MkP, Leaf, Leaf)`
(`vwfResult`, `result_reads`): one final configuration. The steps are not counted here. -/
theorem claim_execution : Claim.Exec P b
    [(⟨⟨rR, [⟨kNode, 1⟩]⟩, 0⟩, kMkP), (⟨⟨rR, []⟩, 1⟩, kLeaf), (⟨⟨rR, []⟩, 2⟩, kLeaf),
      (⟨⟨rR, []⟩, 0⟩, kNode)]
    (.node kNode [.node kMkP [], .node kLeaf [], .node kLeaf []]) :=
  ⟨c0, hzero, _, _, _, run, rfl, _, vwfResult, rfl⟩

/-- Claim `L07.type-safety`: `thm_type_safety` from the initial configuration (`safe_initial`
and `safe_final` are its instances at the first and last configurations of `run`). -/
theorem claim_type_safety : Claim.TypeSafety P b := Claim.TypeSafety.of_admitted admitted hzero

end claims

end SoCal.Examples.Legal.L07
