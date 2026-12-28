/-
Adequacy: capture-avoiding substitution of closed
values is plain substitution and renames no binder.

`Expr.substV` (Subst.lean) is the capture-avoiding substitution the dynamic
rules use: at a binder that would capture a free variable of a substituted
value, it renames the binder. `Expr.substPlain` below is textbook substitution,
which only stops at binders (a bound variable is removed from the
substitution in its scope) and never renames. The two agree whenever every
value the substitution sends a variable to is closed, which is every runtime
use (D-Let-Val, D-Case and D-App substitute location values).
-/
import SoCal.Results.RenameVar

namespace SoCal

mutual
/-- Plain substitution: replace free occurrences, stop at binders, rename
nothing. -/
def Expr.substPlain (s : Var → Option Val) : Expr → Expr
  | .val v => .val (v.substV s)
  | .app f ls vs => .app f ls (vs.map (Val.substV s))
  | .datacon K l vs => .datacon K l (vs.map (Val.substV s))
  | .letE x t e₁ e₂ => .letE x t (e₁.substPlain s) (e₂.substPlain (dropVars s [x]))
  | .letloc l le e => .letloc l le (e.substPlain s)
  | .letregion R τ e => .letregion R τ (e.substPlain s)
  | .case v ps => .case (v.substV s) (Pat.listSubstPlain s ps)
def Pat.listSubstPlain (s : Var → Option Val) : List Pat → List Pat
  | [] => []
  | p :: ps => p.substPlain s :: Pat.listSubstPlain s ps
def Pat.substPlain (s : Var → Option Val) : Pat → Pat
  | .mk K bs e => .mk K bs (e.substPlain (dropVars s (bs.map (·.1))))
end

mutual
/-- The term-variable binders of an expression, in order: each `let`'s and
each clause's. -/
def Expr.varBinders : Expr → List Var
  | .val _ => []
  | .app _ _ _ => []
  | .datacon _ _ _ => []
  | .letE x _ e₁ e₂ => x :: (e₁.varBinders ++ e₂.varBinders)
  | .letloc _ _ e => e.varBinders
  | .letregion _ _ e => e.varBinders
  | .case _ ps => Pat.listVarBinders ps
def Pat.listVarBinders : List Pat → List Var
  | [] => []
  | p :: ps => p.varBinders ++ Pat.listVarBinders ps
def Pat.varBinders : Pat → List Var
  | .mk _ bs e => bs.map (·.1) ++ e.varBinders
end

/-- Every value the substitution introduces is closed. -/
def ClosedRange (s : Var → Option Val) : Prop := ∀ z w, s z = some w → w.vars = []

theorem ClosedRange.dropVars {s : Var → Option Val} (h : ClosedRange s) (xs : List Var) :
    ClosedRange (SoCal.dropVars s xs) := by
  intro z w hz
  simp only [SoCal.dropVars] at hz
  split_ifs at hz
  exact h z w hz

theorem ClosedRange.rangeVars {s : Var → Option Val} (h : ClosedRange s) (xs : List Var) :
    SoCal.rangeVars s xs = [] := by
  simp only [SoCal.rangeVars, List.flatMap_eq_nil_iff]
  intro y _
  cases hs : s y with
  | none => rfl
  | some w => simp [h y w hs]

theorem ClosedRange.vecSubst {xs : List Var} {vs : List Val} (h : ∀ v ∈ vs, v.vars = []) :
    ClosedRange (SoCal.vecSubst xs vs) := by
  intro z w hz
  simp only [SoCal.vecSubst, Option.map_eq_some_iff] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  exact h _ (List.of_mem_zip (List.mem_of_find?_eq_some hp)).2

mutual
/-- For a substitution whose values are closed, the capture-avoiding
substitution is plain substitution. -/
theorem Expr.substV_closed : ∀ (e : Expr) {s : Var → Option Val}, ClosedRange s →
    e.substV s = e.substPlain s
  | .val v, _, _ => by simp [Expr.substV, Expr.substPlain]
  | .app f ls vs, _, _ => by simp [Expr.substV, Expr.substPlain]
  | .datacon K l vs, _, _ => by simp [Expr.substV, Expr.substPlain]
  | .letE x t e₁ e₂, s, h => by
    simp only [Expr.substV, Expr.substPlain]
    rw [(h.dropVars [x]).rangeVars, renameBinders_noCap [] [x] _ (by simp), overlay_none,
      Expr.substV_closed e₁ h, Expr.substV_closed e₂ (h.dropVars [x])]
    rfl
  | .letloc l le e, _, h => by
    simp only [Expr.substV, Expr.substPlain]; rw [Expr.substV_closed e h]
  | .letregion R τ e, _, h => by
    simp only [Expr.substV, Expr.substPlain]; rw [Expr.substV_closed e h]
  | .case v ps, _, h => by
    simp only [Expr.substV, Expr.substPlain]; rw [Pat.listSubstV_closed ps h]
theorem Pat.listSubstV_closed : ∀ (ps : List Pat) {s : Var → Option Val}, ClosedRange s →
    Pat.listSubstV s ps = Pat.listSubstPlain s ps
  | [], _, _ => rfl
  | p :: ps, _, h => by
    simp only [Pat.listSubstV, Pat.listSubstPlain]
    rw [Pat.substV_closed p h, Pat.listSubstV_closed ps h]
theorem Pat.substV_closed : ∀ (p : Pat) {s : Var → Option Val}, ClosedRange s →
    p.substV s = p.substPlain s
  | .mk K bs e, s, h => by
    simp only [Pat.substV, Pat.substPlain]
    rw [(h.dropVars _).rangeVars, renameBinders_noCap [] _ _ (by simp), overlay_none,
      Expr.substV_closed e (h.dropVars _), zip_map_fst_snd]
end

mutual
/-- Plain substitution keeps every term-variable binder. -/
theorem Expr.varBinders_substPlain : ∀ (e : Expr) (s : Var → Option Val),
    (e.substPlain s).varBinders = e.varBinders
  | .val _, _ => rfl
  | .app _ _ _, _ => rfl
  | .datacon _ _ _, _ => rfl
  | .letE x t e₁ e₂, s => by
    simp only [Expr.substPlain, Expr.varBinders]
    rw [Expr.varBinders_substPlain e₁, Expr.varBinders_substPlain e₂]
  | .letloc _ _ e, s => by simp only [Expr.substPlain, Expr.varBinders]; exact Expr.varBinders_substPlain e s
  | .letregion _ _ e, s => by
    simp only [Expr.substPlain, Expr.varBinders]; exact Expr.varBinders_substPlain e s
  | .case _ ps, s => by simp only [Expr.substPlain, Expr.varBinders]; exact Pat.listVarBinders_substPlain ps s
theorem Pat.listVarBinders_substPlain : ∀ (ps : List Pat) (s : Var → Option Val),
    Pat.listVarBinders (Pat.listSubstPlain s ps) = Pat.listVarBinders ps
  | [], _ => rfl
  | p :: ps, s => by
    simp only [Pat.listSubstPlain, Pat.listVarBinders]
    rw [Pat.varBinders_substPlain p s, Pat.listVarBinders_substPlain ps s]
theorem Pat.varBinders_substPlain : ∀ (p : Pat) (s : Var → Option Val),
    (p.substPlain s).varBinders = p.varBinders
  | .mk K bs e, s => by
    simp only [Pat.substPlain, Pat.varBinders]; rw [Expr.varBinders_substPlain e]
end

/-- Adequacy of the substitution encoding ("closed-value
substitution renames nothing"): substituting closed values for variables, the
capture-avoiding substitution is plain substitution and keeps every binder. -/
theorem substV_closed_adequate (e : Expr) {xs : List Var} {vs : List Val}
    (hvs : ∀ v ∈ vs, v.vars = []) :
    e.substVec xs vs = e.substPlain (vecSubst xs vs) ∧
      (e.substVec xs vs).varBinders = e.varBinders := by
  have h := e.substV_closed (ClosedRange.vecSubst (xs := xs) hvs)
  refine ⟨h, ?_⟩
  simp only [Expr.substVec]
  rw [h, Expr.varBinders_substPlain]

/-- In particular for a single location value, the runtime case. -/
theorem subst1_locval_adequate (e : Expr) (x : Var) (l : Loc) :
    e.subst1 x (.locval l) = e.substPlain (vecSubst [x] [.locval l]) ∧
      (e.subst1 x (.locval l)).varBinders = e.varBinders :=
  substV_closed_adequate e (xs := [x]) (vs := [.locval l]) (by simp [Val.vars])

end SoCal
