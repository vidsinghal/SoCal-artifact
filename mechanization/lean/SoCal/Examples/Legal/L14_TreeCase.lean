/-
L14 (legal source program): a `case` over a tree node, in a local region.

Purpose. The L07 tree `Node(MkP, Leaf, Leaf)` is built in a region `R2`
introduced by `letregion` and started by `start`, bound to `t`, and scrutinized
by a `case` with both clauses. Each clause writes `Leaf` at the bootstrap
location `L^R` (T-Case asks one output triple and one located type of every
clause, and T-Pattern forbids a clause result at a binder's location). The
`Node` clause binds the payload at `X1^{R2.(Node,1)}` (a factored binder) and
the two subtrees at `X2^{R2}`, `X3^{R2}` (self-recursive binders). It exercises
T-LetRegion, T-LetLoc-Start, the L07 chain at a non-bootstrap region, T-Case
and T-Pattern with factored and self-recursive binders; and in the run
D-LetRegion (fresh region `Rf`), D-LetLoc-Start (zero cursor at `Rf`), and a
D-Case whose premises are the VWF-Data decomposition of the `Node` it reads: a
factored traversal of the payload at `Rf.(Node,1)` (the `d`/`c`/`g` sequences)
and two self-recursive traversals of the leaves (the `f` sequence), which fix
the cursors of the three fresh binder locations.

Listing: generated from `mechanization/examples/programs/L14.program.json` on its page (atoms `L` = `aL`, `M` = `aM`, `M1` = `aM1`, `M2` = `aM2`, `M3` = `aM3`, `X1` = `aX1`, `X2` = `aX2`, `X3` = `aX3`; regions `R` = `rR`, `R2` = `rR2`; variables `p, l, r, t, x, y, z` = `vp, vl, vr, vt, vx, vy, vz`).
The program data is generated into `SoCal.Examples.Programs.L14`.

Classification: legal source program. Proved: `Admitted P b`; a fifteen-step
run (the fourteenth a D-Case taking the `Node` clause) to `locval(L^R)`, at
`Θ` extended by the fresh region `Rf ↦ Tree`, with final store
`[(Rf.(Node,1)[0], MkP), (Rf.ε[1], Leaf), (Rf.ε[2], Leaf), (Rf.ε[0], Node),
(R.ε[0], Leaf)]`; the D-Case binds `X1, X2, X3` to fresh atoms at cursors
`⟨0⟩` at `Rf.(Node,1)`, `⟨1⟩` and `⟨2⟩` at `Rf.ε`; the result reads back as
`Leaf` at `R.ε[0]`; `thm_type_safety` at the initial and final
configurations.
`B(P;b)` has no `letregion` family, so `Θ_{P;b} = {R ↦ Tree}` and
`R2 ∉ dom Θ_{P;b}` (T-LetRegion's premise); T-LetRegion types the body at
`Θ_{P;b}[R2 ↦ Tree]` (`Θ2`), including both clauses, and masks `R2` out of its
outputs.
-/
import SoCal.Examples.CommonSafety
import SoCal.Examples.ClaimShapes
import SoCal.Examples.Programs.L14

namespace SoCal.Examples.Legal.L14

open SoCal SoCal.Examples

def rRf : Region := ⟨2⟩
def aMf : Atom := ⟨8⟩
def aF1 : Atom := ⟨9⟩
def aF2 : Atom := ⟨10⟩
def aF3 : Atom := ⟨11⟩
def aG1 : Atom := ⟨12⟩
def aG2 : Atom := ⟨13⟩
def aG3 : Atom := ⟨14⟩

/-- The field key `(Node, 1)`. -/
def kN1 : Key := ⟨kNode, 1⟩
/-- `R.ε`, the bootstrap position. -/
def ρ0 : Pos := ⟨rR, []⟩
/-- `R2.ε` and `R2.(Node,1)`. -/
def σ0 : Pos := ⟨rR2, []⟩
def σN1 : Pos := σ0.child kN1
/-- `M^{R2.(Node,1)}`. -/
def mN1 : Loc := ⟨aM, σN1⟩



/-- The clause binders of `Node`, at the scrutinee's region `R`. -/
def bsAt (R : Region) : List (Var × LTy) :=
  [(vx, ⟨tP, ⟨aX1, (⟨R, []⟩ : Pos).child kN1⟩⟩), (vy, ⟨tTree, ⟨aX2, ⟨R, []⟩⟩⟩),
    (vz, ⟨tTree, ⟨aX3, ⟨R, []⟩⟩⟩)]

/-- The clauses, at the scrutinee's region `R`. -/
def patsAt (R : Region) : List Pat := [.mk kLeaf [] eLeafL, .mk kNode (bsAt R) eLeafL]

def bsNode : List (Var × LTy) := bsAt rR2
/-- The generated clauses are `patsAt`'s template at `R2`. -/
theorem pats_eq : pats = patsAt rR2 := rfl

/-- The body under `letloc M^{R2}`, parametrized by the tree's atoms and region,
so that the run can state it after renaming. -/
def build (M M1 M2 M3 : Atom) (R : Region) (last : Expr) : Expr :=
  .letE vp ⟨tP, ⟨M, (⟨R, []⟩ : Pos).child kN1⟩⟩ (.datacon kMkP ⟨M, (⟨R, []⟩ : Pos).child kN1⟩ [])
    (.letloc ⟨M1, ⟨R, []⟩⟩ (.advField ⟨M, ⟨R, []⟩⟩ kNode 1 ⟨tP, ⟨M, (⟨R, []⟩ : Pos).child ⟨kNode, 1⟩⟩⟩)
      (.letloc ⟨M2, ⟨R, []⟩⟩ (.advTags ⟨M1, ⟨R, []⟩⟩ kNode)
        (.letE vl ⟨tTree, ⟨M2, ⟨R, []⟩⟩⟩ (.datacon kLeaf ⟨M2, ⟨R, []⟩⟩ [])
          (.letloc ⟨M3, ⟨R, []⟩⟩ (.after ⟨tTree, ⟨M2, ⟨R, []⟩⟩⟩)
            (.letE vr ⟨tTree, ⟨M3, ⟨R, []⟩⟩⟩ (.datacon kLeaf ⟨M3, ⟨R, []⟩⟩ [])
              (.letE vt ⟨tTree, ⟨M, ⟨R, []⟩⟩⟩ (.datacon kNode ⟨M, ⟨R, []⟩⟩ [.var vp, .var vl, .var vr])
                last))))))

/-- The generated main expression is `build`'s template. -/
theorem main_eq : main = .letregion rR2 tTree (.letloc (Loc.root aM rR2)
    (.start rR2 tTree) (build aM aM1 aM2 aM3 rR2 (.case (.var vt) pats))) := rfl



@[simp] theorem P_decls : P.decls = decls := rfl
@[simp] theorem P_funs : P.funs = [] := rfl
@[simp] theorem P_main : P.main = main := rfl
@[simp] theorem b_R : b.R = rR := rfl
@[simp] theorem b_L : b.L = aL := rfl
@[simp] theorem b_τ : b.τ = tTree := rfl

@[simp] theorem tP_ne_tTree : tP ≠ tTree := by decide
@[simp] theorem tTree_ne_tP : tTree ≠ tP := by decide
@[simp] theorem kNode_ne_kLeaf : kNode ≠ kLeaf := by decide
@[simp] theorem rR2_ne_rR : rR2 ≠ rR := by decide
@[simp] theorem rR_ne_rR2 : rR ≠ rR2 := by decide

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

/-- `B(P;b)` is the bootstrap pair alone: `B(P;b)` has no `letregion`
family. -/
theorem brel_iff {R : Region} {τ : Ty} : BRel P b R τ ↔ R = rR ∧ τ = tTree := by
  simp [BRel, P, b]

theorem hcons : ConsistentAnnotations P b := by
  intro R τ₁ τ₂ h₁ h₂
  rw [brel_iff.1 h₁ |>.2, brel_iff.1 h₂ |>.2]

theorem hdecl : DeclaredAnnotations P b := by
  have hT : ∃ d ∈ P.decls, d.name = tTree :=
    ⟨⟨tTree, [(kLeaf, []), (kNode, [tP, tTree, tTree])]⟩, by simp [P, decls], rfl⟩
  refine ⟨?_, ?_, ?_, hT⟩
  · simp [P, main, pats, eLeafL, Expr.letregions, Pat.listLetregions, Pat.letregions]; exact hT
  · simp [P, main, pats, eLeafL, Expr.starts, LocExpr.starts, Pat.listStarts, Pat.starts]; exact hT
  · simp [P]

theorem hsb : SinglyBound P.main P.funs b.L b.R := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro ab hab
    simp [P, main, pats, eLeafL, Expr.atomBinders,
      Pat.listAtomBinders, Pat.atomBinders] at hab
    rcases hab with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro rb hrb
    simp [P, main, pats, eLeafL, Expr.regionBinders, Pat.listRegionBinders, Pat.regionBinders] at hrb
    subst hrb; decide
  · intro i hi; simp [P] at hi

/-- `Θ_{P;b} = {R ↦ Tree}`. The local region `R2` is not in `dom Θ_{P;b}`
(T-LetRegion reads the body at `Θ_{P;b}[R2 ↦ Tree]`, `Θ2`). -/
theorem theta_iff {R : Region} {τ : Ty} :
    programTheta P b R = some τ ↔ R = rR ∧ τ = tTree :=
  ⟨fun h => brel_iff.1 (brel_of_programTheta h), fun h => programTheta_of hcons (brel_iff.2 h)⟩

theorem hΘ : programTheta P b rR = some tTree := theta_iff.2 ⟨rfl, rfl⟩

/-- `R2 ∉ dom Θ_{P;b}`: T-LetRegion's premise `Θ(R2) = none`. -/
theorem hΘ2_none : programTheta P b rR2 = none := by
  cases h : programTheta P b rR2 with
  | none => rfl
  | some τ => exact absurd (theta_iff.1 h).1 (by decide)

/-- `Θ` inside the `letregion`: `Θ_{P;b}[R2 ↦ Tree]`, the annotation's type. -/
noncomputable abbrev Θ2 : Theta := Function.update (programTheta P b) rR2 (some tTree)

theorem theta2_iff {R : Region} {τ : Ty} :
    Θ2 R = some τ ↔ (R = rR2 ∨ R = rR) ∧ τ = tTree := by
  by_cases h : R = rR2
  · subst h; simp [Θ2, eq_comm]
  · simp [Θ2, theta_iff, h]

/-- `R2 ↦ Tree` holds in the body's `Θ2`, not in `Θ_{P;b}`. -/
theorem hΘ2 : Θ2 rR2 = some tTree := theta2_iff.2 ⟨.inl rfl, rfl⟩
theorem hΘ2R : Θ2 rR = some tTree := theta2_iff.2 ⟨.inr rfl, rfl⟩

/-- At `Θ_{P;b}` only `R` has paths; at `Θ2` both `R2` and `R` do
(`regPath2_iff`). -/
theorem regPath_iff {R : Region} {π : Path} :
    RegPath decls (programTheta P b) R π ↔ R = rR ∧ (π = [] ∨ π = [kN1]) := by
  simp [RegPath, theta_iff, pathOf_iff]

theorem regPath2_iff {R : Region} {π : Path} :
    RegPath decls Θ2 R π ↔ (R = rR2 ∨ R = rR) ∧ (π = [] ∨ π = [kN1]) := by
  simp [RegPath, theta2_iff, pathOf_iff]

/-- At `Θ_{P;b}` only `R` has descendants; at `Θ2` both `R2` and `R` do
(`inDesc2_iff`). -/
theorem inDesc_iff {R : Region} {π π' : Path} :
    InDesc decls (programTheta P b) R π π' ↔
      R = rR ∧ ((π = [] ∧ (π' = [] ∨ π' = [kN1])) ∨ (π = [kN1] ∧ π' = [kN1])) := by
  constructor
  · rintro ⟨τR, τp, πc, h1, h2, h3, rfl⟩
    obtain ⟨hR, rfl⟩ := theta_iff.1 h1
    refine ⟨hR, ?_⟩
    rcases (typeAt_iff _ _ _).1 h2 with ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · rcases (pathOf_iff _ _).1 h3 with rfl | ⟨-, rfl⟩ <;> simp
    · rcases (pathOf_iff _ _).1 h3 with rfl | ⟨h, -⟩
      · simp
      · exact absurd h (by decide)
  · rintro ⟨hR, (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact ⟨tTree, tTree, [], theta_iff.2 ⟨hR, rfl⟩, .nil _, .nil _, rfl⟩
    · exact ⟨tTree, tTree, [kN1], theta_iff.2 ⟨hR, rfl⟩, .nil _,
        (pathOf_iff _ _).2 (.inr ⟨rfl, rfl⟩), rfl⟩
    · exact ⟨tTree, tP, [], theta_iff.2 ⟨hR, rfl⟩, (typeAt_iff _ _ _).2 (.inr ⟨rfl, rfl, rfl⟩),
        .nil _, rfl⟩

theorem inDesc2_iff {R : Region} {π π' : Path} :
    InDesc decls Θ2 R π π' ↔
      (R = rR2 ∨ R = rR) ∧ ((π = [] ∧ (π' = [] ∨ π' = [kN1])) ∨ (π = [kN1] ∧ π' = [kN1])) := by
  constructor
  · rintro ⟨τR, τp, πc, h1, h2, h3, rfl⟩
    obtain ⟨hR, rfl⟩ := theta2_iff.1 h1
    refine ⟨hR, ?_⟩
    rcases (typeAt_iff _ _ _).1 h2 with ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · rcases (pathOf_iff _ _).1 h3 with rfl | ⟨-, rfl⟩ <;> simp
    · rcases (pathOf_iff _ _).1 h3 with rfl | ⟨h, -⟩
      · simp
      · exact absurd h (by decide)
  · rintro ⟨hR, (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact ⟨tTree, tTree, [], theta2_iff.2 ⟨hR, rfl⟩, .nil _, .nil _, rfl⟩
    · exact ⟨tTree, tTree, [kN1], theta2_iff.2 ⟨hR, rfl⟩, .nil _,
        (pathOf_iff _ _).2 (.inr ⟨rfl, rfl⟩), rfl⟩
    · exact ⟨tTree, tP, [], theta2_iff.2 ⟨hR, rfl⟩, (typeAt_iff _ _ _).2 (.inr ⟨rfl, rfl, rfl⟩),
        .nil _, rfl⟩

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

/-! ### Freshness helpers -/

/-- Every atom a family holds lies in `S`. -/
def FamIn (S : Set Atom) (F : Path → Option Atom) : Prop := ∀ π a, F π = some a → a ∈ S

theorem famIn_const {Θ : Theta} {S : Set Atom} {R : Region} {L : Atom} (h : L ∈ S) :
    FamIn S (constFam decls Θ R L) := by
  intro π a hF; unfold constFam at hF; split_ifs at hF; cases hF; exact h

theorem famIn_desc {Θ : Theta} {S : Set Atom} {F : Path → Option Atom} {R : Region} {π : Path}
    {L : Atom} (hF : FamIn S F) (h : L ∈ S) : FamIn S (famDescUpdate decls Θ F R π L) := by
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

theorem aenv_ins_atoms {A : AEnv} {R : Region} {a : Atom} (hA : a ∉ A.atoms) :
    a ∉ (A.insertUnstarted R).atoms := by
  rintro ⟨R', F', π, hA', hF'⟩
  by_cases hR : R' = R
  · subst hR; simp [AEnv.insertUnstarted] at hA'
  · rw [AEnv.insertUnstarted, Function.update_of_ne hR] at hA'; exact hA ⟨R', F', π, hA', hF'⟩

theorem aenv_start_atoms {Θ : Theta} {A : AEnv} {R : Region} {L a : Atom} (hA : a ∉ A.atoms)
    (ha : a ≠ L) : a ∉ (A.start decls Θ R L).atoms := by
  rintro ⟨R', F', π, hA', hF'⟩
  by_cases hR : R' = R
  · subst hR; simp [AEnv.start] at hA'; subst hA'
    exact ha (by simpa using famIn_const (Θ := Θ) (S := {L}) (R := R') rfl _ _ hF')
  · rw [AEnv.start, Function.update_of_ne hR] at hA'; exact hA ⟨R', F', π, hA', hF'⟩

theorem bootA_atoms {a L : Atom} {R : Region} (ha : a ≠ L) :
    a ∉ (bootA decls (programTheta P b) R L).atoms := by
  rintro ⟨R', F', π, hA', hF'⟩
  unfold bootA at hA'; split_ifs at hA'; cases hA'
  exact ha (by simpa using famIn_const (Θ := programTheta P b) (S := {L}) (R := R) rfl _ _ hF')


theorem aenv_set_lt {A : AEnv} {R : Region} {F : Path → Option Atom} {a : Atom}
    (hA : a ∉ A.atoms) (hF : FamIn {x | x.id < a.id} F) : a ∉ (A.set R (.started F)).atoms :=
  aenv_set_atoms hA hF (by simp)

theorem notin_atoms_diff {X Y : LocSet} {a : Atom} (h : a ∉ LocSet.atoms X) :
    a ∉ LocSet.atoms (X \ Y) := fun ⟨l, hl, he⟩ => h ⟨l, hl.1, he⟩

theorem notin_atoms_union {X Y : LocSet} {a : Atom} (h : a ∉ LocSet.atoms X)
    (h' : a ∉ LocSet.atoms Y) : a ∉ LocSet.atoms (X ∪ Y) := by
  rintro ⟨l, hl | hl, he⟩
  · exact h ⟨l, hl, he⟩
  · exact h' ⟨l, hl, he⟩

theorem notin_atoms_insert {X : LocSet} {l : Loc} {a : Atom} (h : a ∉ LocSet.atoms X)
    (ha : a ≠ l.atom) : a ∉ LocSet.atoms (insert l X) := by
  rintro ⟨l', hl | hl, he⟩
  · subst hl; exact ha he.symm
  · exact h ⟨l', hl, he⟩

theorem notin_atoms_single {l : Loc} {a : Atom} (ha : a ≠ l.atom) :
    a ∉ LocSet.atoms ({l} : LocSet) := by
  rintro ⟨l', hl, he⟩; simp at hl; subst hl; exact ha he.symm

theorem notin_atoms_empty {a : Atom} : a ∉ LocSet.atoms (∅ : LocSet) := fun ⟨_, hl, _⟩ => hl

theorem notin_atoms_setOf {L a : Atom} {Q : Loc → Prop} (ha : a ≠ L) :
    a ∉ LocSet.atoms {l | l.atom = L ∧ Q l} := by
  rintro ⟨l, hl, he⟩; exact ha (he.symm.trans hl.1)

theorem notin_atoms_root {Θ : Theta} {L a : Atom} {R : Region} (ha : a ≠ L) :
    a ∉ LocSet.atoms (rootFamily decls Θ L R) := by
  rintro ⟨l, hl, he⟩; exact ha (he.symm.trans hl.1)

/-! ### The T-Program derivation -/

/-- The factored chain `L₀ = M, L₁ = M1`. -/
def fch (j : ℕ) : Atom := if j = 0 then aM else aM1
/-- The self-recursive chain `L'₀ = M2, L'₁ = M3`. -/
def sch (t : ℕ) : Atom := if t = 0 then aM2 else aM3

local macro "wsimp" : tactic => `(tactic| simp [ρ0, σ0, σN1, mN1, kN1, Pos.child, Pos.extend,
  Loc.root, rootFamily, bootA, constFam, famDescUpdate, famUpdate, AEnv.set, AEnv.start,
  AEnv.insertUnstarted, AEnv.remove, Function.update_apply, InFieldLinks, LocExpr.IsAdvField, aL, aM, aM1, aM2,
  aM3, aX1, aX2, aX3, rR, rR2, kNode, kLeaf, kMkP, Loc.mk.injEq, Pos.mk.injEq, AtomFreshEnvs,
  TEnv.atoms, LocSet.atoms, CEnv.atoms, locAtoms, LocExpr.locs, AObs, regPath_iff, inDesc_iff,
  regPath_update, inDesc_update, Θ2, theta_iff, pathOf_iff, typeAt_iff, Key.mk.injEq, vp, vl, vr, vt, vx, vy, vz, fch, sch,
  RegionFreshEnvs, TEnv.regions, LocSet.regions, CEnv.regions, AEnv.regionsOcc, locRegions,
  LocExpr.bareRegions])

attribute [local simp] hΘ

/-- `Leaf L^R []` at any environments whose allocation environment still holds
the bootstrap family at `R` and whose pending set holds `L^R` and at most `L`
below it: both clauses' body. -/
noncomputable def leafL (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet)
    (hA : A rR = some (.started (constFam decls (programTheta P b) rR aL)))
    (hN : (⟨aL, ρ0⟩ : Loc) ∈ N) (hlink : ¬ InFieldLinks C ⟨aL, ρ0⟩)
    (hbelow : ∀ Lx, (⟨Lx, ⟨rR, [kN1]⟩⟩ : Loc) ∈ N → Lx = aL) :
    HasType decls [] Θ2 ⟨Γ, Sg, C, A, N, U,
      A.set rR (.started (famDescUpdate decls Θ2
        (constFam decls (programTheta P b) rR aL) rR [] aL)),
      ((N \ ({⟨aL, ρ0⟩} : LocSet)) \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored [] tTree ∧ l = ⟨aL, ρ0⟩}) \
        {l | l.atom = aL ∧ l.pos.region = rR ∧ ∃ (κ : Key) (π' : Path),
          PathOf decls tTree (κ :: π') ∧ κ.con ≠ kLeaf ∧ l.pos.path = [] ++ κ :: π'},
      ((U \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored [] tTree ∧ l = ⟨aL, ρ0.child ⟨kLeaf, j⟩⟩}) \
        {l | ∃ t, t < ([] : List Ty).length - numFactored [] tTree ∧ l = ⟨aL, ρ0⟩}) ∪ ({⟨aL, ρ0⟩} : LocSet),
      eLeafL, ⟨tTree, ⟨aL, ρ0⟩⟩⟩ :=
  HasType.tData _ _ _ _ _ _ kLeaf aL ρ0 [] tTree tTree [] (fun _ => aL) (fun _ => aL) _
    inC_Leaf hΘ2R (.nil _) rfl rfl
    (fun j h1 h2 => absurd h2 (by simp; omega))
    (fun h => absurd h (by simp))
    (fun k h1 h2 => absurd h2 (by simp; omega))
    hN hlink
    (fun j h1 h2 => absurd h2 (by simp; omega))
    (fun π' h hne Lx hLx => by
      rcases (pathOf_iff _ _).1 h with h | ⟨-, rfl⟩
      · exact absurd h hne
      · exact ⟨hbelow Lx hLx, kN1, [], rfl, by simp [kN1]⟩)
    ⟨fun h => absurd h (by simp), fun _ => ⟨⟨by wsimp, .inr ⟨_, aL, hA, by wsimp, rfl⟩⟩, hN⟩⟩
    (fun j h1 h2 => absurd h2 (by simp; omega))
    (fun t ht => absurd ht (by simp))
    hA
    (fun j => absurd j.2 (by simp))
    (fun t => absurd t.2 (by simp))


/-- Freshness of an atom for an allocation environment built by the rules. -/
local macro "atac" : tactic => `(tactic| ((try simp only [P_decls]); (repeat' (first
  | with_reducible apply aenv_set_lt
  | with_reducible apply aenv_start_atoms
  | with_reducible apply aenv_ins_atoms
  | with_reducible apply bootA_atoms
  | with_reducible apply famIn_desc
  | with_reducible apply famIn_upd
  | with_reducible apply famIn_const
  | simp [aL, aM, aM1, aM2, aM3, aX1, aX2, aX3])); done))

/-- Freshness of an atom for a location set built by the rules. -/
local macro "ltac" : tactic => `(tactic| ((try simp only [P_decls]); (repeat' (first
  | with_reducible apply notin_atoms_diff
  | with_reducible apply notin_atoms_union
  | with_reducible apply notin_atoms_insert
  | with_reducible apply notin_atoms_single
  | with_reducible apply notin_atoms_empty
  | with_reducible apply notin_atoms_setOf
  | with_reducible apply notin_atoms_root
  | simp [Loc.root, mN1, aL, aM, aM1, aM2, aM3, aX1, aX2, aX3])); done))

/-- A location set, read off by `wsimp`, has no member at a given region. -/
local macro "ntac" : tactic => `(tactic| (wsimp; intro x; intros; simp_all))

/-- Freshness of an atom for a map `Γ` or `C` built by updates. -/
local macro "mtac" : tactic => `(tactic| (
  rintro ⟨x, t, h, he⟩
  simp only [Function.update_apply] at h
  (try split_ifs at h) <;> cases h <;> (try subst_vars) <;>
    simp [Loc.root, locAtoms, LocExpr.locs, mN1, aL, aM, aM1, aM2, aM3, aX1, aX2, aX3] at he))

theorem hprog : ∃ A' N' U', Nonempty
    (ProgType (programTheta P b) P b.R b.L A' N' U' ⟨tTree, Loc.root aL rR⟩) := by
  refine ⟨_, _, _, ⟨ProgType.tProg _ _ _ _ tTree wfDecl (fun i => absurd i.2 (by simp))
    List.nodup_nil ⟨by simp, by simp [main, pats, eLeafL, Expr.locvals, Val.locvals,
      Pat.listLocvals, Pat.locvals]⟩ hΘ
    (HasType.tRegion _ _ _ _ _ _ _ _ _ rR2 tTree _ _ hΘ2_none ?hfreshR
    (HasType.tStart _ _ _ _ _ _ _ _ _ aM rR2 tTree _ _ (by wsimp) hΘ2 ?hfreshM ?hNM (by wsimp)
    (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vp tP mN1 _ _ _
      -- MkP at M^{R2.(Node,1)}
      (HasType.tData _ _ _ _ _ _ kMkP aM σN1 [] tP tTree [] (fun _ => aM) (fun _ => aM)
        (constFam P.decls Θ2 rR2 aM)
        inC_MkP hΘ2 typeAt_N1 rfl rfl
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
      -- letloc M1^{R2} = advanceField M^{R2} (Node,1) beyond P@M^{R2.(Node,1)}
      (HasType.tAdvField _ _ _ _ _ _ _ _ _ aM1 aM aM σ0 kNode 1 tP _ _ _
        (by wsimp) (by wsimp) (by wsimp) (by wsimp) tof_N1
        ⟨le_rfl, rfl, fun _ => aM, rfl, rfl, fun k h1 h2 => absurd h2 (by omega)⟩
        ?hfresh1 ?hN1 (by wsimp) (Function.update_self _ _ _)
      -- letloc M2^{R2} = advanceTags M1^{R2} for Node
      (HasType.tAdvTags _ _ _ _ _ _ _ _ _ aM2 aM1 aM σ0 kNode tTree tTree [tP, tTree, tTree] _ _ _
        (by wsimp) (by wsimp) hΘ2 (.nil _) inC_Node (by simp)
        ⟨rfl, by wsimp, 1, fch, rfl, rfl, fun i h1 h2 => by
          obtain rfl : i = 1 := by omega
          exact ⟨kNode, 1, ⟨tP, ⟨aM, σ0.child ⟨kNode, 1⟩⟩⟩, by wsimp⟩⟩
        ⟨by simp, rfl, fch, rfl, by simp [fch], fun k h1 h2 => by
          obtain rfl : k = 1 := by simp at h2; omega
          exact ⟨tP, tof_N1, by wsimp⟩⟩
        (fun κ π' h Lx hLx => by
          exfalso
          rcases (pathOf_iff _ _).1 h with h | ⟨-, h⟩
          · simp at h
          · simp at h; obtain ⟨rfl, rfl⟩ := h; revert hLx; wsimp)
        ?hfresh2 ?hN2 (by wsimp) (Function.update_self _ _ _)
      (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vl tTree ⟨aM2, σ0⟩ _ _ _
        -- Leaf at M2^{R2}
        (HasType.tData _ _ _ _ _ _ kLeaf aM2 σ0 [] tTree tTree [] (fun _ => aM2) (fun _ => aM2) _
          inC_Leaf hΘ2 (.nil _) rfl rfl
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
      -- letloc M3^{R2} = after Tree@M2^{R2}
      (HasType.tAfter _ _ _ _ _ _ _ _ _ aM3 aM2 σ0 tTree tTree _ _ _
        (by wsimp) (by wsimp) hΘ2 (.nil _) (by wsimp) (by wsimp)
        (fun h => absurd rfl h)
        (fun πc h hne l hl heq => by
          rcases (pathOf_iff _ _).1 h with h | ⟨-, rfl⟩
          · exact hne h
          · obtain ⟨a, r, p⟩ := l
            revert hl heq; wsimp; intro h1 h2 h3 h4 h5; subst h4 h5; simp_all)
        ?hfresh3 ?hN3 (by wsimp) (Function.update_self _ _ _)
      (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vr tTree ⟨aM3, σ0⟩ _ _ _
        -- Leaf at M3^{R2}
        (HasType.tData _ _ _ _ _ _ kLeaf aM3 σ0 [] tTree tTree [] (fun _ => aM3) (fun _ => aM3) _
          inC_Leaf hΘ2 (.nil _) rfl rfl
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
      (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vt tTree ⟨aM, σ0⟩ _ _ _
        -- Node at M^{R2}
        (HasType.tData _ _ _ _ _ _ kNode aM σ0 [.var vp, .var vl, .var vr] tTree tTree
          [tP, tTree, tTree] fch sch _
          inC_Node hΘ2 (.nil _) rfl rfl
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
            | ⟨0, _⟩ => HasType.tVar _ _ _ _ _ _ vp tP tTree mN1 (by wsimp) (by wsimp)
                hΘ2 typeAt_N1)
          (fun t => match t with
            | ⟨0, _⟩ => HasType.tVar _ _ _ _ _ _ vl tTree tTree ⟨aM2, σ0⟩ (by wsimp) (by wsimp)
                hΘ2 (.nil _)
            | ⟨1, _⟩ => HasType.tVar _ _ _ _ _ _ vr tTree tTree ⟨aM3, σ0⟩ (by wsimp) (by wsimp)
                hΘ2 (.nil _)))
        -- case t of Leaf -> Leaf L^R [] | Node (x, y, z) -> Leaf L^R []
        (HasType.tCase _ _ _ _ _ _ _ _ _ (.var vt) tTree ⟨aM, σ0⟩ pats _
          (HasType.tVar _ _ _ _ _ _ vt tTree tTree ⟨aM, σ0⟩ (by wsimp) (by wsimp) hΘ2 (.nil _))
          (by decide)
          (fun K' τs' h => by
            rw [P_decls, inCtors_iff] at h
            rcases h with ⟨h, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
            · exact absurd h (by decide)
            · exact ⟨_, List.mem_cons_self .., rfl⟩
            · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl⟩)
          (fun i => match i with
            | ⟨0, _⟩ =>
              PatType.tPat tTree ⟨aM, σ0⟩ _ _ _ _ _ _ _ _ _ kLeaf [] eLeafL _ [] inC_Leaf rfl
                (fun i hi => absurd hi (by simp)) (by simp) List.nodup_nil List.nodup_nil (by simp)
                (leafL _ _ _ _ _ _ (by wsimp) (by wsimp) (by wsimp) (fun Lx h => by revert h; wsimp))
            | ⟨1, _⟩ =>
              PatType.tPat tTree ⟨aM, σ0⟩ _ _ _ _ _ _ _ _ _ kNode bsNode eLeafL _
                [tP, tTree, tTree] inC_Node rfl
                (fun i hi hi' => by
                  simp [bsNode, bsAt] at hi
                  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
                    simp [bsNode, bsAt, σ0, kN1])
                ?hfreshX (by decide) (by decide) (by simp [bsNode, bsAt, Loc.root, aL, aX1, aX2, aX3])
                (leafL _ _ _ _ _ _ (by wsimp) (by wsimp) (by wsimp) (fun Lx h => by revert h; wsimp))
            | ⟨n + 2, h⟩ => absurd h (by simp [pats])))))))))))
    (by simp [Loc.root]) ?hNR ?hUR)
    ?hdisch ?hroot⟩⟩
  case hfreshR => refine ⟨by wsimp, by wsimp, by wsimp, by wsimp, ?_, by wsimp⟩; ntac
  case hfreshM => refine ⟨by wsimp, by wsimp, by wsimp, ?_, ?_, by wsimp⟩ <;> first | atac | ltac
  case hNM => wsimp
  case hfresh1 => refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | mtac | ltac | atac
  case hN1 => wsimp; exact ⟨1, le_rfl, le_rfl, by decide⟩
  case hfresh2 => refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | mtac | ltac | atac
  case hN2 => wsimp
  case hfresh3 => refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | mtac | ltac | atac
  case hN3 => wsimp
  case hfreshX =>
    intro bn hb
    simp [bsNode, bsAt] at hb
    rcases hb with rfl | rfl | rfl <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | mtac | ltac | atac
  case hdisch =>
    ext ⟨a, r, p⟩; wsimp; intro h1 h2 h3; subst h1 h2; rcases h3 with rfl | rfl <;> simp
  case hroot => wsimp
  case hNR =>
    wsimp
    rintro ⟨a, ⟨r, p⟩⟩ h hne4 h4 hne1 hx hne0 h0 hr
    have h1' := hx 1 le_rfl le_rfl
    subst hr
    rcases p with _ | ⟨k, _ | ⟨k2, p⟩⟩ <;> simp_all <;> tauto
  case hUR => wsimp

theorem typable : Typable P b := by
  obtain ⟨A', N', U', h⟩ := hprog
  exact ⟨A', N', U', _, h⟩

theorem admitted : Admitted P b := ⟨hcons, hdecl, hsb, typable⟩

/-! ### The run: fifteen steps -/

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

/-- `Θ_{P;b}` extended by the fresh region `Rf ↦ Tree` of D-LetRegion. -/
noncomputable def Θ1 : Theta := Function.update (programTheta P b) rRf (some tTree)

theorem Θ1_Rf : Θ1 rRf = some tTree := by simp [Θ1]
theorem Θ1_R : Θ1 rR = some tTree := by rw [Θ1, Function.update_of_ne (by decide)]; exact hΘ

/-- `Rf.ε`, `Rf.(Node,1)` and `Mf^{Rf.(Node,1)}`. -/
def τ0 : Pos := ⟨rRf, []⟩
def τN1 : Pos := τ0.child kN1
def fN1 : Loc := ⟨aMf, τN1⟩

/-- The clauses after the renaming `R2 ↦ Rf`. -/
def patsF : List Pat := patsAt rRf

/-- The initial location map `{L^R ↦ c₀}`. -/
def M0 : MEnv := initM b c0
def M1 : MEnv := Function.update M0 ⟨aMf, τ0⟩ (some c0)
def M2 : MEnv := Function.update M1 ⟨aF1, τ0⟩ (some (c0.replace kN1 (cz 1)))
def M3 : MEnv := Function.update M2 ⟨aF2, τ0⟩ (some (cT 0 (cz 1)).tagNext)
def M4 : MEnv := Function.update M3 ⟨aF3, τ0⟩ (some (cT 2 (cz 1)))

/-- The store once the tree is built at `Rf`. -/
def S4 : Store := [(⟨τN1, 0⟩, kMkP), (⟨τ0, 1⟩, kLeaf), (⟨τ0, 2⟩, kLeaf), (⟨τ0, 0⟩, kNode)]
/-- The final store. -/
def SFin : Store := S4 ++ [(⟨ρ0, 0⟩, kLeaf)]
def eFin : Expr := .val (.locval ⟨aL, ρ0⟩)

/-- The traversal of a written payload `MkP` at `ρ`, from `⟨0⟩` to `⟨1⟩`. -/
def vwfP (S : Store) (ρ : Pos) (h : Holds S ρ 0 kMkP) : VWF decls S ρ (cz 0) tP (cz 1) :=
  VWF.data ρ 0 (fun _ => none) tP kMkP [] 0 0 (fun _ => cz 0) (fun j => j.elim0)
    (fun j => j.elim0) (fun _ => cz 1) (isCursor_P 0) h inC_MkP rfl rfl rfl (fun j => j.elim0)
    (fun j => j.elim0) (fun j => j.elim0) rfl (fun k => k.elim0)

/-- The traversal of a written `Leaf` at `ρ[i]`. -/
def vwfLeaf (S : Store) (ρ : Pos) (i : ℕ) (g : Cursor) (hg : IsCursor decls tP g)
    (h : Holds S ρ i kLeaf) : VWF decls S ρ (cT i g) tTree (cT (i + 1) g) :=
  VWF.data ρ i _ tTree kLeaf [] 0 0 (fun _ => cT i g) (fun j => j.elim0)
    (fun j => j.elim0) (fun _ => cT (i + 1) g) (isCursor_T i g hg) h inC_Leaf rfl rfl rfl
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) rfl (fun k => k.elim0)

theorem proj_c0 : c0.proj [kN1] = some (cz 0) := by simp [c0, cT, Cursor.proj]

theorem M0_root : M0 ⟨aL, ρ0⟩ = some c0 := by simp [M0, initM, Loc.root, ρ0]
theorem M1_Mf : M1 ⟨aMf, τ0⟩ = some c0 := by simp [M1]
theorem M2_Mf : M2 ⟨aMf, τ0⟩ = some c0 := by
  rw [M2, Function.update_of_ne (by simp [aMf, aF1])]; exact M1_Mf
theorem M2_F1 : M2 ⟨aF1, τ0⟩ = some (cT 0 (cz 1)) := by simp [M2, c0, replace_cT]
theorem M3_Mf : M3 ⟨aMf, τ0⟩ = some c0 := by
  rw [M3, Function.update_of_ne (by simp [aMf, aF2])]; exact M2_Mf
theorem M3_F2 : M3 ⟨aF2, τ0⟩ = some (cT 1 (cz 1)) := by simp [M3]; rfl
theorem M4_Mf : M4 ⟨aMf, τ0⟩ = some c0 := by
  rw [M4, Function.update_of_ne (by simp [aMf, aF3])]; exact M3_Mf
theorem M4_F3 : M4 ⟨aF3, τ0⟩ = some (cT 2 (cz 1)) := by simp [M4]
theorem M4_root : M4 ⟨aL, ρ0⟩ = some c0 := by
  simp [M4, M3, M2, M1, M0, initM, Loc.root, ρ0, τ0, aL, aMf, aF1, aF2, aF3]

theorem notin_M0_atoms {a : Atom} (ha : a ≠ aL) : a ∉ M0.atoms := by
  rintro ⟨l, hl, he⟩
  by_cases h : l = Loc.root aL rR
  · subst h; exact ha he.symm
  · simp [M0, initM, Function.update_of_ne h] at hl

theorem notin_M_upd {M : MEnv} {l : Loc} {c : Option Cursor} {a : Atom} (hM : a ∉ M.atoms)
    (ha : a ≠ l.atom) : a ∉ MEnv.atoms (Function.update M l c) := by
  rintro ⟨l', hl, he⟩
  by_cases h : l = l'
  · subst h; exact ha he.symm
  · rw [Function.update_of_ne (Ne.symm h)] at hl; exact hM ⟨l', hl, he⟩

theorem notin_M4_atoms {a : Atom} (h0 : a ≠ aL) (h1 : a ≠ aMf) (h2 : a ≠ aF1) (h3 : a ≠ aF2)
    (h4 : a ≠ aF3) : a ∉ M4.atoms :=
  notin_M_upd (notin_M_upd (notin_M_upd (notin_M_upd (notin_M0_atoms h0) h1) h2) h3) h4

/-- The tree-building body after both renamings, from the `advanceField` on. -/
def tail4 : Expr :=
  .letloc ⟨aM1, τ0⟩ (.advField ⟨aMf, τ0⟩ kNode 1 ⟨tP, ⟨aMf, τ0.child ⟨kNode, 1⟩⟩⟩)
    (.letloc ⟨aM2, τ0⟩ (.advTags ⟨aM1, τ0⟩ kNode)
      (.letE vl ⟨tTree, ⟨aM2, τ0⟩⟩ (.datacon kLeaf ⟨aM2, τ0⟩ [])
        (.letloc ⟨aM3, τ0⟩ (.after ⟨tTree, ⟨aM2, τ0⟩⟩)
          (.letE vr ⟨tTree, ⟨aM3, τ0⟩⟩ (.datacon kLeaf ⟨aM3, τ0⟩ [])
            (.letE vt ⟨tTree, ⟨aMf, τ0⟩⟩ (.datacon kNode ⟨aMf, τ0⟩ [.locval fN1, .var vl, .var vr])
              (.case (.var vt) patsF))))))

/-- The final location map: `M4` with the D-Case's three fresh binder locations. -/
def MFin : MEnv := M4.extendList [(⟨aG1, τN1⟩, cz 0), (⟨aG2, τ0⟩, cT 1 (cz 1)),
  (⟨aG3, τ0⟩, cT 2 (cz 1))]

theorem MFin_root : MFin ⟨aL, ρ0⟩ = some c0 := by
  simp [MFin, MEnv.extendList, aL, aG1, aG2, aG3]; exact M4_root

local macro "rsimp" : tactic => `(tactic| simp [Ctx.fill, AtomRen.expr, RegRen.expr, Expr.mapLocs,
  AtomRen.loc, RegRen.loc, RegRen.pos, Region.rename, Loc.mapAtom, Atom.rename, Val.mapLocs,
  LocExpr.mapLocs, LTy.mapLoc, Pat.listMapLocs, Pat.mapLocs, Loc.root, build, tail4, patsF, patsAt, pats, kN1,
  bsAt, eLeafL, Pos.child, τ0, τN1, fN1, ρ0, aL, aM, aM1, aM2, aM3, aX1, aX2, aX3, aMf, aF1, aF2,
  aF3, rR, rR2, rRf, Expr.subst1, Expr.substV, Val.substV, vecSubst, dropVars, rangeVars,
  Expr.freeVars, Val.vars, renameBinders, overlay, Pat.listSubstV, Pat.substV, Pat.listFreeVars,
  Pat.freeVars, vp, vl, vr, vt, vx, vy, vz])

/-- The run, in exactly 15 steps. -/
theorem run_steps : SoCal.Exec.NSteps P.decls P.funs 15 (programTheta P b) [] (initM b c0) P.main
    Θ1 SFin MFin eFin := by
  -- 1. D-LetRegion, fresh region `Rf`
  refine ns_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _
    (BStep.letRegion (programTheta P b) [] M0 rR2 tTree _ rRf
      ⟨by simp [Store.regions], ?frR, by decide, by simp [funsRegions], ?frΘ⟩ (by open_region))⟩
    (e₁' := .letloc (Loc.root aM rRf) (.start rRf tTree) (build aM aM1 aM2 aM3 rRf
      (.case (.var vt) patsF))) (by rsimp) ?_
  case frR =>
    rintro ⟨l, hl, he⟩
    by_cases h : l = Loc.root aL rR
    · subst h; simp [Loc.root, rR, rRf] at he
    · simp [M0, initM, Function.update_of_ne h] at hl
  case frΘ =>
    cases h : programTheta P b rRf with
    | none => rfl
    | some τ => exact absurd (theta_iff.1 h).1 (by simp [rRf, rR])
  -- 2. D-LetLoc-Start at `Rf`, fresh `Mf`, the zero cursor of `Tree`
  refine ns_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _
    (BStep.letLocStart Θ1 [] M0 aM rRf tTree _ aMf c0 Θ1_Rf hzero
      ⟨notin_M0_atoms (by decide), by decide, by simp [funsAtoms]⟩ (by open_atom))⟩
    (e₁' := build aMf aM1 aM2 aM3 rRf (.case (.var vt) patsF)) (by rsimp) ?_
  -- 3. D-DataConstructor `MkP` at `Mf^{Rf.(Node,1)}`, under `let p`
  refine ns_cons ⟨Step.ctx (.letC vp ⟨tP, fN1⟩ .hole _) _ _ _ (.datacon kMkP fN1 []) _ _ _ _
    (BStep.dataCon Θ1 [] M1 kMkP fN1 [] 0 (fun _ => none)
      ⟨[], [kN1], tTree, tTree, c0, M1_Mf, rfl, Θ1_Rf, .nil _,
        (pathOf_iff _ _).2 (.inr ⟨rfl, rfl⟩), proj_c0⟩)⟩ rfl ?_
  -- 4. D-Let-Val for `p`
  refine ns_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))⟩
    (e₁' := tail4) (by rsimp) ?_
  -- 5. D-LetLoc-Advance-Field for `M1`, fresh `F1`: traverse the `MkP` at `Rf.(Node,1)`
  refine ns_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _
    (BStep.letLocField (hwo := by decide) Θ1 _ M1 aM1 aMf aMf τ0 kNode 1 tP _ aF1 c0 (cz 0) (cz 1)
      ⟨[], [], tTree, tTree, c0, M1_Mf, rfl, Θ1_Rf, .nil _, .nil _, rfl⟩ proj_c0
      (vwfP _ _ ⟨0, rfl⟩)
      ⟨notin_M_upd (notin_M0_atoms (by decide)) (by decide), by decide, by simp [funsAtoms]⟩ (by open_atom))⟩
    (e₁' := .letloc ⟨aM2, τ0⟩ (.advTags ⟨aF1, τ0⟩ kNode)
      (.letE vl ⟨tTree, ⟨aM2, τ0⟩⟩ (.datacon kLeaf ⟨aM2, τ0⟩ [])
        (.letloc ⟨aM3, τ0⟩ (.after ⟨tTree, ⟨aM2, τ0⟩⟩)
          (.letE vr ⟨tTree, ⟨aM3, τ0⟩⟩ (.datacon kLeaf ⟨aM3, τ0⟩ [])
            (.letE vt ⟨tTree, ⟨aMf, τ0⟩⟩ (.datacon kNode ⟨aMf, τ0⟩ [.locval fN1, .var vl, .var vr])
              (.case (.var vt) patsF))))))
    (by rsimp) ?_
  -- 6. D-LetLoc-Advance-Tags for `M2` from `F1^{Rf}`, fresh `F2`
  refine ns_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _
    (BStep.letLocTags Θ1 _ M2 aM2 aF1 τ0 kNode _ aF2 (cT 0 (cz 1))
      ⟨[], [], tTree, tTree, _, M2_F1, rfl, Θ1_Rf, .nil _, .nil _, rfl⟩
      ⟨notin_M_upd (notin_M_upd (notin_M0_atoms (by decide)) (by decide)) (by decide), by decide,
        by simp [funsAtoms]⟩ (by open_atom))⟩
    (e₁' := .letE vl ⟨tTree, ⟨aF2, τ0⟩⟩ (.datacon kLeaf ⟨aF2, τ0⟩ [])
        (.letloc ⟨aM3, τ0⟩ (.after ⟨tTree, ⟨aF2, τ0⟩⟩)
          (.letE vr ⟨tTree, ⟨aM3, τ0⟩⟩ (.datacon kLeaf ⟨aM3, τ0⟩ [])
            (.letE vt ⟨tTree, ⟨aMf, τ0⟩⟩ (.datacon kNode ⟨aMf, τ0⟩ [.locval fN1, .var vl, .var vr])
              (.case (.var vt) patsF)))))
    (by rsimp) ?_
  -- 7. D-DataConstructor `Leaf` at `F2^{Rf}` (index 1), under `let l`
  refine ns_cons ⟨Step.ctx (.letC vl ⟨tTree, ⟨aF2, τ0⟩⟩ .hole _) _ _ _
    (.datacon kLeaf ⟨aF2, τ0⟩ []) _ _ _ _
    (BStep.dataCon Θ1 _ M3 kLeaf ⟨aF2, τ0⟩ [] 1 _
      ⟨[], [], tTree, tTree, _, M3_F2, rfl, Θ1_Rf, .nil _, .nil _, rfl⟩)⟩ rfl ?_
  -- 8. D-Let-Val for `l`
  refine ns_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))⟩
    (e₁' := .letloc ⟨aM3, τ0⟩ (.after ⟨tTree, ⟨aF2, τ0⟩⟩)
          (.letE vr ⟨tTree, ⟨aM3, τ0⟩⟩ (.datacon kLeaf ⟨aM3, τ0⟩ [])
            (.letE vt ⟨tTree, ⟨aMf, τ0⟩⟩
              (.datacon kNode ⟨aMf, τ0⟩ [.locval fN1, .locval ⟨aF2, τ0⟩, .var vr])
              (.case (.var vt) patsF))))
    (by rsimp) ?_
  -- 9. D-LetLoc-After for `M3` from `F2^{Rf}`, fresh `F3`: traverse the left `Leaf`
  refine ns_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _
    (BStep.letLocAfter (hwo := by decide) Θ1 _ M3 aM3 aF2 τ0 tTree _ aF3 (cT 1 (cz 1)) (cT 2 (cz 1))
      ⟨[], [], tTree, tTree, _, M3_F2, rfl, Θ1_Rf, .nil _, .nil _, rfl⟩
      (vwfLeaf _ τ0 1 (cz 1) (isCursor_P 1) ⟨1, rfl⟩)
      ⟨notin_M_upd (notin_M_upd (notin_M_upd (notin_M0_atoms (by decide)) (by decide))
        (by decide)) (by decide), by decide, by simp [funsAtoms]⟩ (by open_atom))⟩
    (e₁' := .letE vr ⟨tTree, ⟨aF3, τ0⟩⟩ (.datacon kLeaf ⟨aF3, τ0⟩ [])
            (.letE vt ⟨tTree, ⟨aMf, τ0⟩⟩
              (.datacon kNode ⟨aMf, τ0⟩ [.locval fN1, .locval ⟨aF2, τ0⟩, .var vr])
              (.case (.var vt) patsF)))
    (by rsimp) ?_
  -- 10. D-DataConstructor `Leaf` at `F3^{Rf}` (index 2), under `let r`
  refine ns_cons ⟨Step.ctx (.letC vr ⟨tTree, ⟨aF3, τ0⟩⟩ .hole _) _ _ _
    (.datacon kLeaf ⟨aF3, τ0⟩ []) _ _ _ _
    (BStep.dataCon Θ1 _ M4 kLeaf ⟨aF3, τ0⟩ [] 2 _
      ⟨[], [], tTree, tTree, _, M4_F3, rfl, Θ1_Rf, .nil _, .nil _, rfl⟩)⟩ rfl ?_
  -- 11. D-Let-Val for `r`
  refine ns_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))⟩
    (e₁' := .letE vt ⟨tTree, ⟨aMf, τ0⟩⟩
              (.datacon kNode ⟨aMf, τ0⟩ [.locval fN1, .locval ⟨aF2, τ0⟩, .locval ⟨aF3, τ0⟩])
              (.case (.var vt) patsF))
    (by rsimp) ?_
  -- 12. D-DataConstructor `Node` at `Mf^{Rf}` (index 0), under `let t`
  refine ns_cons ⟨Step.ctx (.letC vt ⟨tTree, ⟨aMf, τ0⟩⟩ .hole _) _ _ _
    (.datacon kNode ⟨aMf, τ0⟩ _) _ _ _ _
    (BStep.dataCon Θ1 _ M4 kNode ⟨aMf, τ0⟩ _ 0 _
      ⟨[], [], tTree, tTree, _, M4_Mf, rfl, Θ1_Rf, .nil _, .nil _, rfl⟩)⟩ rfl ?_
  -- 13. D-Let-Val for `t`
  refine ns_cons ⟨Step.ctx .hole _ _ _ _ _ _ _ _ (BStep.letVal _ _ _ _ _ _ _ (by decide) (by decide))⟩
    (e₁' := .case (.locval ⟨aMf, τ0⟩) patsF) (by rsimp) ?_
  -- 14. D-Case, clause `Node`: the VWF-Data decomposition of the `Node` at `Rf.ε[0]`
  refine ns_cons ⟨Step.ctx .hole _ _ _ (.case (.locval ⟨aMf, τ0⟩) patsF) _ _ _ _
    (BStep.case (hwo := by decide) (hpos := by
      intro h hh; rcases h with _ | _ | _ | h <;> first | rfl | exact absurd hh (by simp [bsAt]))
      Θ1 S4 M4 ⟨aMf, τ0⟩ patsF 0 _ kNode tTree [tP, tTree, tTree] 1 (bsAt rRf) eLeafL
      1 2 (fun j => if j.1 = 0 then c0 else cT 0 (cz 1)) (fun _ => cz 0) (fun _ => cz 1)
      (fun k => cT (k.1 + 1) (cz 1)) [aG1, aG2, aG3]
      ⟨[], [], tTree, tTree, c0, M4_Mf, rfl, Θ1_Rf, .nil _, .nil _, rfl⟩
      ⟨3, rfl⟩ inC_Node rfl ?huniq rfl
      (fun h hh _ => by
        simp [bsAt] at hh
        rcases (show h = 0 ∨ h = 1 ∨ h = 2 by omega) with rfl | rfl | rfl <;> rfl)
      (by simp) rfl rfl
      (fun j => match j with | ⟨0, _⟩ => proj_c0)
      (fun j => match j with | ⟨0, _⟩ => vwfP S4 _ ⟨0, rfl⟩)
      (fun j => match j with | ⟨0, _⟩ => (replace_cT 0 (cz 0) (cz 1)).symm) rfl
      (fun k => match k with
        | ⟨0, _⟩ => vwfLeaf S4 τ0 1 (cz 1) (isCursor_P 1) ⟨1, rfl⟩
        | ⟨1, _⟩ => vwfLeaf S4 τ0 2 (cz 1) (isCursor_P 1) ⟨2, rfl⟩)
      rfl (by decide)
      (fun a ha => by
        simp at ha
        rcases ha with rfl | rfl | rfl <;>
          exact ⟨notin_M4_atoms (by decide) (by decide) (by decide) (by decide) (by decide),
            by decide, by simp [funsAtoms]⟩) (by decide) (by decide) (by decide) (by decide) (by open_case))⟩
    (e₁' := eLeafL) (by rsimp; simp [Atom.renameVec, Expr.substVec, Expr.substV, aG1, aG2, aG3]) ?_
  case huniq =>
    intro κ' bs' e' h
    rcases κ' with _ | _ | κ'
    · simp [patsF, patsAt, kLeaf, kNode] at h
    · rfl
    · simp [patsF, patsAt] at h
  -- 15. D-DataConstructor `Leaf` at `L^R` (index 0): the clause body
  exact ns_cons ⟨Step.ctx .hole _ _ _ eLeafL _ _ _ _
    (BStep.dataCon Θ1 S4 _ kLeaf ⟨aL, ρ0⟩ [] 0 _
      ⟨[], [], tTree, tTree, c0, MFin_root, rfl, Θ1_R, .nil _, .nil _, rfl⟩)⟩ rfl (.zero _ _ _ _)

theorem run : MultiStep P.decls P.funs (programTheta P b) [] (initM b c0) P.main
    Θ1 SFin MFin eFin :=
  run_steps.multi

/-- The final store: the tree at `Rf` (payload, two leaves, `Node` tag), then the
clause's `Leaf` at `R.ε[0]`. -/
theorem final_store : SFin =
    [(⟨⟨rRf, [⟨kNode, 1⟩]⟩, 0⟩, kMkP), (⟨⟨rRf, []⟩, 1⟩, kLeaf), (⟨⟨rRf, []⟩, 2⟩, kLeaf),
      (⟨⟨rRf, []⟩, 0⟩, kNode), (⟨⟨rR, []⟩, 0⟩, kLeaf)] := rfl

/-- The result `L^R` reads back as `Leaf`: the traversal of `Tree` from the zero
cursor at `R.ε` reads `Leaf` at `R.ε[0]` and ends at `⟨1⟩`. -/
def vwfResult : VWF decls SFin ρ0 c0 tTree (cT 1 (cz 0)) :=
  vwfLeaf SFin ρ0 0 (cz 0) (isCursor_P 0) ⟨4, rfl⟩

theorem result_reads : Nonempty (VWF decls SFin ρ0 c0 tTree (cT 1 (cz 0))) := ⟨vwfResult⟩

theorem result_tags : vwfResult.reads = {⟨ρ0, 0⟩} ∧ Holds SFin ρ0 0 kLeaf := by
  refine ⟨?_, ⟨4, rfl⟩⟩
  simp [vwfResult, vwfLeaf, VWF.reads]

/-- The scrutinized tree, read back over the final store from the zero cursor at
`Rf.ε`: `Node` at `Rf.ε[0]`, `MkP` at `Rf.(Node,1)[0]`, `Leaf` at `Rf.ε[1]` and
`Rf.ε[2]`. This is the traversal D-Case decomposed. -/
def vwfTree : VWF decls SFin τ0 c0 tTree (cT 3 (cz 1)) :=
  VWF.data τ0 0 _ tTree kNode [tP, tTree, tTree] 1 2
    (fun j => if j.1 = 0 then c0 else cT 0 (cz 1)) (fun _ => cz 0) (fun _ => cz 1)
    (fun k => cT (k.1 + 1) (cz 1)) (isCursor_T 0 _ (isCursor_P 0))
    ⟨3, rfl⟩ inC_Node (by simp) rfl rfl
    (fun j => match j with | ⟨0, _⟩ => proj_c0)
    (fun j => match j with | ⟨0, _⟩ => vwfP SFin _ ⟨0, rfl⟩)
    (fun j => match j with | ⟨0, _⟩ => (replace_cT 0 (cz 0) (cz 1)).symm) rfl
    (fun k => match k with
      | ⟨0, _⟩ => vwfLeaf SFin τ0 1 (cz 1) (isCursor_P 1) ⟨1, rfl⟩
      | ⟨1, _⟩ => vwfLeaf SFin τ0 2 (cz 1) (isCursor_P 1) ⟨2, rfl⟩)

theorem tree_tags : vwfTree.reads = {⟨τ0, 0⟩, ⟨τN1, 0⟩, ⟨τ0, 1⟩, ⟨τ0, 2⟩} ∧
    Holds SFin τ0 0 kNode ∧ Holds SFin τN1 0 kMkP ∧ Holds SFin τ0 1 kLeaf ∧
      Holds SFin τ0 2 kLeaf := by
  refine ⟨?_, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩⟩
  ext a
  simp only [vwfTree, vwfP, vwfLeaf, VWF.reads]
  simp [Fin.exists_fin_two, Fin.exists_fin_one]
  simp [VWF.reads]
  rw [or_assoc]; rfl

/-- The D-Case bound the clause's three binder locations to fresh atoms at the
cursors its VWF premises fixed: the payload's start `⟨0⟩` at `Rf.(Node,1)`, the
left subtree's start `⟨1⟩` and the right subtree's start `⟨2⟩` at `Rf.ε`; each
reads back its field over the final store. -/
theorem case_binders :
    MFin ⟨aG1, τN1⟩ = some (cz 0) ∧ MFin ⟨aG2, τ0⟩ = some (cT 1 (cz 1)) ∧
      MFin ⟨aG3, τ0⟩ = some (cT 2 (cz 1)) ∧
      Nonempty (VWF decls SFin τN1 (cz 0) tP (cz 1)) ∧
      Nonempty (VWF decls SFin τ0 (cT 1 (cz 1)) tTree (cT 2 (cz 1))) ∧
      Nonempty (VWF decls SFin τ0 (cT 2 (cz 1)) tTree (cT 3 (cz 1))) := by
  refine ⟨?_, ?_, ?_, ⟨vwfP SFin _ ⟨0, rfl⟩⟩, ⟨vwfLeaf SFin τ0 1 (cz 1) (isCursor_P 1) ⟨1, rfl⟩⟩,
    ⟨vwfLeaf SFin τ0 2 (cz 1) (isCursor_P 1) ⟨2, rfl⟩⟩⟩ <;>
    simp [MFin, MEnv.extendList, τN1, τ0, aG1, aG2, aG3]

/-! ### Type safety, instantiated -/

theorem safe_initial : CfgWF P.decls P.funs (programTheta P b) b [] (initM b c0) P.main tTree := by
  obtain ⟨A', N', U', ⟨Dp⟩⟩ := hprog
  exact (thm_type_safety hcons hdecl hsb Dp hzero (.refl _ _ _ _)).2.1

/-- At the end of the run: `Θ1` extends `Θ_{P;b}` and the final configuration is
well formed. -/
theorem safe_final : Theta.Ext (programTheta P b) Θ1 ∧
    CfgWF P.decls P.funs Θ1 b SFin MFin eFin tTree ∧ eFin.IsVal := by
  obtain ⟨A', N', U', ⟨Dp⟩⟩ := hprog
  have h := thm_type_safety hcons hdecl hsb Dp hzero run
  exact ⟨h.1, h.2.1, trivial⟩

/-! ### The catalog's claims

Each theorem below states one claim of `mechanization/examples/programs/L14.claims.json` in the
shape `SoCal.Examples.Claim` gives its kind; `SoCal.Examples.Programs.Claims` (generated) checks it
against the claims file. Admission is `admitted` itself. -/

section claims

open SoCal.Exec

/-- Claim `L14.execution`: the run `run_steps` reaches `locval(L^R)` in exactly 15 steps; its final
store `SFin` (`final_store`) has 5 events in all, writes no address twice, has these events at `R`
(the bootstrap region; the others are in the regions the run allocated), and reads `Leaf` from `R.ε`
(`vwfResult`): one final configuration. -/
theorem claim_execution : Claim.ExecStepsStore P b 15 5
    [(⟨⟨rR, []⟩, 0⟩, kLeaf)]
    (.node kLeaf []) :=
  ⟨c0, hzero, _, _, _, run_steps, rfl, rfl, by decide, _, vwfResult, rfl⟩

/-- Claim `L14.type-safety`: `thm_type_safety` from the initial configuration. -/
theorem claim_type_safety : Claim.TypeSafety P b := Claim.TypeSafety.of_admitted admitted (hzero)

end claims

end SoCal.Examples.Legal.L14
