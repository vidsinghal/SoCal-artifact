/-
The capture-avoiding substitution `Expr.substV` depends on name order, at an
OPEN term only, and the step relation never exercises that dependence.

`Expr.substV` renames a capturing binder to `Var.freshFor avoid`, one past the
largest index in `avoid`. That canonical choice reads the order of variable
indices, so the operation does not commute with a permutation of variables
(`subst_not_equivariant`).

Counterexample, variables only (no atom, region, store or `M` involved):
- `x = ⟨1⟩`, `z = ⟨2⟩`, and `σ` the swap of `⟨2⟩` and `⟨5⟩`.
- `e₂ = let z = z in x`; `e₂[z/x] = let ⟨3⟩ = z in z`: the binder `z` captures
  the substituted `z`, and is renamed to `freshFor [2, 1, 2] = ⟨3⟩`.
- `(σ e₂)[σ z/σ x] = let ⟨6⟩ = ⟨5⟩ in ⟨5⟩` (`freshFor [5, 1, 5] = ⟨6⟩`), while
  the σ-image of `e₂[z/x]` is `let ⟨3⟩ = ⟨5⟩ in ⟨5⟩`.

The dynamic rules do not reach this: `substV` renames a binder only when the
binder bears the name of a substituted variable, which is a clash (`Clash`),
and at a clash D-Let-Val and D-Case freshen the subject's binders with a supply
fresh for the transition before substituting (`FStep`), so `substV` renames
nothing there. `letVal_clash` shows the plain contraction does not apply at
`r = let x = z in e₂`. A configuration typed at the empty variable environment
substitutes location values only (CORRESPONDENCE.md, "Representation
choices", item 2).
-/
import SoCal.Dynamic

namespace SoCal.Findings.EquivarianceOrder

open SoCal

/-- A variable permutation's action on values. -/
def Val.permV (σ : Var → Var) : Val → Val
  | .var x => .var (σ x)
  | .locval l => .locval l

mutual
/-- A variable permutation's action on expressions: every term-variable
occurrence, binders included. A call's function name is not a term variable
(interpretation point 5), so it is left alone. -/
def Expr.permV (σ : Var → Var) : Expr → Expr
  | .val v => .val (Val.permV σ v)
  | .app f ls vs => .app f ls (vs.map (Val.permV σ))
  | .datacon K l vs => .datacon K l (vs.map (Val.permV σ))
  | .letE x t e₁ e₂ => .letE (σ x) t (Expr.permV σ e₁) (Expr.permV σ e₂)
  | .letloc l le e => .letloc l le (Expr.permV σ e)
  | .letregion R τ e => .letregion R τ (Expr.permV σ e)
  | .case v ps => .case (Val.permV σ v) (Pat.listPermV σ ps)
def Pat.listPermV (σ : Var → Var) : List Pat → List Pat
  | [] => []
  | p :: ps => Pat.permV σ p :: Pat.listPermV σ ps
def Pat.permV (σ : Var → Var) : Pat → Pat
  | .mk K bs e => .mk K (bs.map fun b => (σ b.1, b.2)) (Expr.permV σ e)
end

/-- The swap of `⟨2⟩` and `⟨5⟩`, a bijection on variables. -/
def σ : Var → Var := fun y => if y = ⟨2⟩ then ⟨5⟩ else if y = ⟨5⟩ then ⟨2⟩ else y

theorem σ_involutive : ∀ y, σ (σ y) = y := by
  intro ⟨n⟩; unfold σ; by_cases h2 : n = 2 <;> by_cases h5 : n = 5 <;> simp_all

def t : LTy := ⟨⟨0⟩, ⟨⟨0⟩, ⟨⟨0⟩, []⟩⟩⟩
def x : Var := ⟨1⟩
def z : Var := ⟨2⟩
def e₂ : Expr := .letE z t (.val (.var z)) (.val (.var x))
def r : Expr := .letE x t (.val (.var z)) e₂
/-- The contractum D-Let-Val gives at `r`. -/
def r' : Expr := .letE ⟨3⟩ t (.val (.var z)) (.val (.var z))

theorem r'_eq : e₂.subst1 x (.var z) = r' := by rfl

/-- The renamed contractum, `σ r'`. -/
theorem σr' : Expr.permV σ r' = .letE ⟨3⟩ t (.val (.var ⟨5⟩)) (.val (.var ⟨5⟩)) := by rfl

/-- What D-Let-Val gives at the renamed redex `σ r`. -/
theorem σr_contractum : (Expr.permV σ e₂).subst1 (σ x) (.var (σ z)) =
    .letE ⟨6⟩ t (.val (.var ⟨5⟩)) (.val (.var ⟨5⟩)) := by rfl

/-- The substitution operation is not equivariant at this open term: the
σ-image of `e₂[z/x]` is not `(σ e₂)[σ z/σ x]`. -/
theorem subst_not_equivariant :
    Expr.permV σ (e₂.subst1 x (.var z)) ≠ (Expr.permV σ e₂).subst1 (σ x) (.var (σ z)) := by
  rw [r'_eq, σr', σr_contractum]
  intro h
  simp at h

/-- D-Let-Val's plain contraction does not apply at `r`: the inner binder `z`
bears the name of the substituted value `z` (a clash), so the rule freshens
the binders of the continuation with a supply fresh for the transition
(`FStep.letVal`) and the canonical choice of `Expr.substV` is not exercised. -/
theorem letVal_clash (DD : Decls) (FD : List FunDecl) (whole : Expr) (Θ Θ' : Theta)
    (S S' : Store) (M M' : MEnv) (q : Expr) :
    IsEmpty (BStep DD FD whole Θ S M r Θ' S' M' q) := ⟨fun B => by
  unfold r at B
  cases B with
  | letVal _ _ _ _ hcd hnc => exact hnc (by decide)⟩

end SoCal.Findings.EquivarianceOrder
