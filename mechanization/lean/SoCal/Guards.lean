/-
Where the dynamic rules' term operations are defined on raw terms.

A rule applies only when every operation its where-block names is defined.
`Freshen` and value substitution are defined on a clause-distinct subject:
every clause of the term binds pairwise distinct variables and pairwise
distinct annotation atoms (`Expr.ClauseDistinct`).

Value substitution is capture-avoiding in the three namespaces. The names of a
value are a variable's own name, and a location value's atom and region. A
binder of the subject clashes with the substituted values when it bears one of
their names (`Clash`): a `let` or clause variable, a `letloc` or clause
annotation atom, a `letregion` region. Without a clash the substitution is the
plain replacement.

T-Pattern's distinctness premises give clause-distinctness of every typed term
(`HasType.clauseDistinct`, Results/ClauseDistinct).
-/
import SoCal.StaticDefs

namespace SoCal

/-! ### Clause-distinct terms -/

mutual
/-- The Boolean test for `Expr.ClauseDistinct`. -/
def Expr.clauseDistinctB : Expr → Bool
  | .val _ => true
  | .app _ _ _ => true
  | .datacon _ _ _ => true
  | .letE _ _ e₁ e₂ => e₁.clauseDistinctB && e₂.clauseDistinctB
  | .letloc _ _ e => e.clauseDistinctB
  | .letregion _ _ e => e.clauseDistinctB
  | .case _ ps => Pat.listClauseDistinctB ps
def Pat.listClauseDistinctB : List Pat → Bool
  | [] => true
  | p :: ps => p.clauseDistinctB && Pat.listClauseDistinctB ps
def Pat.clauseDistinctB : Pat → Bool
  | .mk _ bs e =>
    decide (bs.map (·.1)).Nodup && decide (bs.map (·.2.loc.atom)).Nodup && e.clauseDistinctB
end

/-- Every clause anywhere in the term binds pairwise distinct variables and
pairwise distinct annotation atoms. -/
def Expr.ClauseDistinct (e : Expr) : Prop := e.clauseDistinctB = true

/-- The clause binds pairwise distinct variables and pairwise distinct
annotation atoms, and its branch is clause-distinct. -/
def Pat.ClauseDistinct (p : Pat) : Prop := p.clauseDistinctB = true

instance (e : Expr) : Decidable e.ClauseDistinct :=
  inferInstanceAs (Decidable (e.clauseDistinctB = true))

instance (p : Pat) : Decidable p.ClauseDistinct :=
  inferInstanceAs (Decidable (p.clauseDistinctB = true))

theorem Expr.clauseDistinct_val (v : Val) : (Expr.val v).ClauseDistinct := rfl
theorem Expr.clauseDistinct_app (f : Var) (ls : List Loc) (vs : List Val) :
    (Expr.app f ls vs).ClauseDistinct := rfl
theorem Expr.clauseDistinct_datacon (K : Con) (l : Loc) (vs : List Val) :
    (Expr.datacon K l vs).ClauseDistinct := rfl

theorem Expr.clauseDistinct_letE {x : Var} {t : LTy} {e₁ e₂ : Expr} :
    (Expr.letE x t e₁ e₂).ClauseDistinct ↔ e₁.ClauseDistinct ∧ e₂.ClauseDistinct := by
  simp [Expr.ClauseDistinct, Expr.clauseDistinctB]

theorem Expr.clauseDistinct_letloc {l : Loc} {le : LocExpr} {e : Expr} :
    (Expr.letloc l le e).ClauseDistinct ↔ e.ClauseDistinct := by
  simp [Expr.ClauseDistinct, Expr.clauseDistinctB]

theorem Expr.clauseDistinct_letregion {R : Region} {τ : Ty} {e : Expr} :
    (Expr.letregion R τ e).ClauseDistinct ↔ e.ClauseDistinct := by
  simp [Expr.ClauseDistinct, Expr.clauseDistinctB]

theorem Pat.clauseDistinct_mk {K : Con} {bs : List (Var × LTy)} {e : Expr} :
    (Pat.mk K bs e).ClauseDistinct ↔
      (bs.map (·.1)).Nodup ∧ (bs.map (·.2.loc.atom)).Nodup ∧ e.ClauseDistinct := by
  simp [Pat.ClauseDistinct, Expr.ClauseDistinct, Pat.clauseDistinctB, and_assoc]

theorem Pat.listClauseDistinctB_iff : ∀ ps : List Pat,
    Pat.listClauseDistinctB ps = true ↔ ∀ p ∈ ps, p.ClauseDistinct
  | [] => by simp [Pat.listClauseDistinctB]
  | p :: ps => by
    simp [Pat.listClauseDistinctB, Pat.listClauseDistinctB_iff ps, Pat.ClauseDistinct]

theorem Expr.clauseDistinct_case {v : Val} {ps : List Pat} :
    (Expr.case v ps).ClauseDistinct ↔ ∀ p ∈ ps, p.ClauseDistinct := by
  simp only [Expr.ClauseDistinct, Expr.clauseDistinctB]
  exact Pat.listClauseDistinctB_iff ps

/-! ### The binders a value substitution can clash with -/

mutual
/-- The term variables a term's binders bind (`let`s and clause binders). -/
def Expr.bvars : Expr → List Var
  | .val _ => []
  | .app _ _ _ => []
  | .datacon _ _ _ => []
  | .letE x _ e₁ e₂ => x :: (e₁.bvars ++ e₂.bvars)
  | .letloc _ _ e => e.bvars
  | .letregion _ _ e => e.bvars
  | .case _ ps => Pat.listBvars ps
def Pat.listBvars : List Pat → List Var
  | [] => []
  | p :: ps => p.bvars ++ Pat.listBvars ps
def Pat.bvars : Pat → List Var
  | .mk _ bs e => bs.map (·.1) ++ e.bvars
end

/-- A binder of `e` bears a name of one of the values `vs`: a `let` or clause
variable is a variable among them, or a `letloc` or clause annotation atom is
the atom of a location value among them, or a `letregion` region is the region
of one. -/
def Clash (vs : List Val) (e : Expr) : Prop :=
  (∃ v ∈ vs, ∃ x ∈ v.vars, x ∈ e.bvars) ∨
  (∃ v ∈ vs, ∃ l ∈ v.locs, l.atom ∈ e.atomBinders.map Prod.fst) ∨
  (∃ v ∈ vs, ∃ l ∈ v.locs, l.pos.region ∈ e.regionBinders.map Prod.fst)

instance (vs : List Val) (e : Expr) : Decidable (Clash vs e) := by
  unfold Clash; infer_instance

end SoCal
