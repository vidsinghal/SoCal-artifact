/-
Section "Located Types, Values, Expressions, Functions, and Programs":
gr:locatedtypes, gr:locexpr, gr:termgrammar, gr:functiondecl, gr:program-top,
def:function-lookup, gr:evalctx, def:evalfocus.

Names are nominal and terms are not quotiented by α-equivalence
(CORRESPONDENCE.md, "Representation choices"): every binder carries its own name.
-/
import SoCal.Cursors

namespace SoCal

/-- Located types `τ@loc` (gr:locatedtypes). -/
structure LTy where
  ty  : Ty
  loc : Loc
deriving DecidableEq, Repr

/-- Type schemes `∀_{L⃗^{R⃗}}. τ̂⃗ → τ̂` (gr:locatedtypes): the quantified
locations (atoms at their regions' roots), the argument located types and the
result located type. -/
structure Scheme where
  quant : List (Atom × Region)
  args  : List LTy
  res   : LTy
deriving DecidableEq, Repr

/-- Location expressions (gr:locexpr). -/
inductive LocExpr where
  /-- `(start R : τ)` -/
  | start (R : Region) (τ : Ty)
  /-- `advanceTags L^ρ for K` -/
  | advTags (l : Loc) (K : Con)
  /-- `(after τ̂)` -/
  | after (t : LTy)
  /-- `advanceField L^ρ (K, j) beyond τ̂` -/
  | advField (l : Loc) (K : Con) (j : ℕ) (t : LTy)
deriving DecidableEq, Repr

/-- Values `v ::= x | locval(L^ρ)` (gr:termgrammar). -/
inductive Val where
  | var (x : Var)
  | locval (l : Loc)
deriving DecidableEq, Repr

mutual
/-- Expressions (gr:termgrammar). -/
inductive Expr where
  /-- a value `v` -/
  | val (v : Val)
  /-- `f [L⃗^ρ⃗] v⃗` -/
  | app (f : Var) (locs : List Loc) (args : List Val)
  /-- `K L^ρ v⃗` -/
  | datacon (K : Con) (dst : Loc) (args : List Val)
  /-- `let x : τ̂ = e₁ in e₂` -/
  | letE (x : Var) (t : LTy) (e₁ e₂ : Expr)
  /-- `letloc L^ρ = le in e` -/
  | letloc (l : Loc) (le : LocExpr) (e : Expr)
  /-- `letregion R : τ in e` -/
  | letregion (R : Region) (τ : Ty) (e : Expr)
  /-- `case v of pat⃗` -/
  | case (v : Val) (pats : List Pat)

/-- Patterns `K (x : τ̂)⃗ → e` (gr:termgrammar). -/
inductive Pat where
  | mk (K : Con) (binders : List (Var × LTy)) (body : Expr)
end

/-- The constructor a clause matches. -/
def Pat.con : Pat → Con
  | .mk K _ _ => K

/-- Function declarations `f : ts ; f x⃗ = e` (gr:functiondecl). The two
occurrences of `f` are one metavariable, hence one name. -/
structure FunDecl where
  name   : Var
  scheme : Scheme
  params : List Var
  body   : Expr

/-- Top-level programs `dd⃗ ; fd⃗ ; e` (gr:program-top). -/
structure Program where
  decls : Decls
  funs  : List FunDecl
  main  : Expr

/-- `Function(f) = (ts, x⃗, e)` (def:function-lookup): the scheme, parameters
and body `fd⃗` declares for `f`, a definite description: it holds only when the
declaration named `f` is unique. -/
def FunctionLookup (FD : List FunDecl) (f : Var) (ts : Scheme) (xs : List Var) (e : Expr) :
    Prop :=
  ∃ fd ∈ FD, fd.name = f ∧ fd.scheme = ts ∧ fd.params = xs ∧ fd.body = e ∧
    ∀ fd' ∈ FD, fd'.name = f → fd' = fd

/-- Evaluation contexts `E ::= [] | let x : τ̂ = E in e₂` (gr:evalctx). -/
inductive Ctx where
  | hole
  | letC (x : Var) (t : LTy) (E : Ctx) (e₂ : Expr)

/-- `E[e₀]`, the context with `e₀` filling its hole (gr:evalctx). -/
def Ctx.fill : Ctx → Expr → Expr
  | .hole, e₀ => e₀
  | .letC x t E e₂, e₀ => .letE x t (E.fill e₀) e₂

/-- The number of `let` layers of a context. -/
def Ctx.depth : Ctx → ℕ
  | .hole => 0
  | .letC _ _ E _ => E.depth + 1

/-- The evaluation focus `focus(e)` (def:evalfocus): the `e₀` with
`e = E[e₀]` for the largest `E`, i.e. descend into the bound expression of every
leading `let`, stopping at the first expression that is not a `let`. -/
def Expr.focus : Expr → Expr
  | .letE _ _ e₁ _ => e₁.focus
  | e => e

/-- Whether an expression is a value `v`. -/
def Expr.IsVal : Expr → Prop
  | .val _ => True
  | _ => False

end SoCal
