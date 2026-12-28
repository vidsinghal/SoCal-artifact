/-
I05 (illegal: `¬ Typable`, at every bootstrap): `after` a location that has
not been written.

Purpose. `after Nat@L^R` names the position just past the complete value at
`L^R`. T-LetLoc-After asks that value to exist: `L'^ρ ∈ Σ` (complete),
`L'^ρ ∈ U` (consumable) and `L'^ρ ∉ N` (no longer pending). Here `L^R` is the
bootstrap destination and nothing has been written there: T-Program types the
main expression at `Σ = ∅`, `U = ∅`, and `N = {L^{R.π}}`, which holds `L^R`.
The first two premises fail at every bootstrap (`after_premises` shows any
derivation needs them, and T-Program's `Σ` and `U` are empty); the third fails
at `b` (`pending_at_boot`). The body `Z L^R []`, the write that would make `L^R` complete, comes
after the `letloc`, which is the mistake the example shows.

Listing: generated on its page from `mechanization/examples/programs/I05.Nat.program.json` (variant `Nat`) (type `Nat` = `tNat`; constructors `Z` = `kZ`, `S` = `kS`; atoms `L` =
`aL`, `L1` = `aL1`; region `R` = `rR`). The program data are generated into `SoCal.Examples.Programs.I05_Nat`.

Pairing: legal L07 takes `after` of a location only once the value there is
written. The second program of this file, `PTree`, is L07 with its `after` moved
before that write (the document's example ex-after-unwritten; Rocq
`SoCal/Examples/AfterUnwritten.v`; everything else identical, the identity is
not checked in Lean), and is rejected
the same way (`rejected_tree`, premise `L'^ρ ∈ Σ`).

Classification: illegal, `¬ Typable P b` (T-LetLoc-After, premises
`L'^ρ ∈ Σ`, `L'^ρ ∈ U`, `L'^ρ ∉ N`, at `L'^ρ = L^R`). Proved at every bootstrap
(`rejected_all`).
-/
import SoCal.Examples.Common
import SoCal.Examples.Programs.I05
import SoCal.Examples.Programs.I05_Nat

namespace SoCal.Examples.Illegal.I05

open SoCal SoCal.Examples

/-- T-LetLoc-After (the only rule concluding at this `letloc`) asks, at any
environments, that `L^R` be complete, consumable and not pending. -/
theorem after_premises {DD : Decls} {FD : List FunDecl} {Θ : Theta} {Γ : TEnv} {Sg : LocSet}
    {C : CEnv} {A A' : AEnv} {N U N' U' : LocSet} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', main, t⟩) :
    Loc.root aL rR ∈ Sg ∧ Loc.root aL rR ∈ U ∧ Loc.root aL rR ∉ N := by
  cases D with
  | tAfter _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hS _ _ hU hN => exact ⟨hS, hU, hN⟩

/-- No T-Program derivation exists at any bootstrap data: T-Program's `Σ` and
`U` are empty. -/
theorem rejected_all : ∀ b : Boot, ¬ Typable P b := by
  intro b h
  obtain ⟨_, _, _, _, _, _, ⟨D⟩⟩ := h.main
  exact (after_premises D).2.1

/-- No T-Program derivation exists at `b`, for any output triple and located
type. -/
theorem rejected : ¬ Typable P b := rejected_all b

theorem hcons : ConsistentAnnotations P b := by
  intro R τ₁ τ₂ h₁ h₂
  simp [BRel, P, main, b, Expr.letregions] at h₁ h₂
  rw [h₁.2, h₂.2]

/-- The third premise fails at `b` too: T-Program's pending set
`{L^{R.π} | π ∈ paths(R)}` holds `L^R`. -/
theorem pending_at_boot : Loc.root aL rR ∈ rootFamily P.decls (programTheta P b) b.L b.R :=
  ⟨rfl, rfl, tNat, programTheta_boot hcons, .nil _⟩

/-! ### Second program: legal L07 with its `after` moved before the write

Legal L07 (the running example's tree node) takes `after Tree@L2^R` once the
left subtree `Leaf L2^R []` is written. Here that `letloc` is moved one line
up, before the write; everything else is L07's program (names and numbering
as in `SoCal.Examples.Legal.L07`). T-LetLoc-After's premise
`L2^R ∈ Σ` fails here: `Σ` holds only the payload `L^{R.(Node,1)}`, which T-Let
added.

The program is generated from `mechanization/examples/programs/I05.Tree.program.json` (variant `Tree`; listing on
`mechanization/examples/illegal/I05-AfterUnwritten.md`): L07's main with the `letloc L3^R = after
Tree@L2^R` line before `let l : Tree@L2^R = Leaf L2^R [] in`.
(types `P` = `tP`, `Tree` = `tTree`; constructors `MkP` = `kMkP`, `Leaf` =
`kLeaf`, `Node` = `kNode`; atoms `L2` = `aL2`, `L3` = `aL3`; variables `p` =
`vp`, `l` = `vl`, `r` = `vr`; the rest as above.) -/

def ρ0 : Pos := ⟨rR, []⟩
/-- `L^{R.(Node,1)}`. -/
def lN1 : Loc := ⟨aL, ρ0.child ⟨kNode, 1⟩⟩

/-- At any environments where `L2^R` is not already complete, no judgment
types `mainTree`: the `after`'s premise `L2^R ∈ Σ` meets `Σ ∪ {L^{R.(Node,1)}}`. -/
theorem tree_untypable {DD : Decls} {FD : List FunDecl} {Θ : Theta} {Γ : TEnv} {Sg : LocSet}
    {C : CEnv} {A A' : AEnv} {N U N' U' : LocSet} {t : LTy} (hS : (⟨aL2, ρ0⟩ : Loc) ∉ Sg)
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', mainTree, t⟩) : False := by
  cases D with
  | tLet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₂ =>
    cases D₂ with
    | tAdvField =>
      rename_i D
      cases D with
      | tAdvTags =>
        rename_i D
        cases D with
        | tAfter _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hS' =>
          rcases hS' with h | h
          · exact hS h
          · simp [lN1, ρ0, Pos.child, aL, aL2] at h

/-- No T-Program derivation of the reordered L07 program exists at any
bootstrap data (T-Program's `Σ` is empty). -/
theorem rejected_tree : ∀ b : Boot, ¬ Typable PTree b := by
  intro b h
  obtain ⟨_, _, _, _, _, _, ⟨D⟩⟩ := h.main
  exact tree_untypable (Set.notMem_empty _) D

end SoCal.Examples.Illegal.I05
