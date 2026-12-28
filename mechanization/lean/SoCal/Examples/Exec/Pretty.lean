/-
A printer for programs in the listing syntax of `mechanization/examples/`. It is used
only to check, at build time (`#guard`), that the listing an example documents is the
program it proves things about; no proof depends on it.

Names are printed from tables (datatypes, constructors, function names); an atom
`⟨n⟩` prints as `Ln`, a region `⟨n⟩` as `Rn` and a variable `⟨n⟩` as `xn` unless the
variable table names it. A function whose name is missing from the table prints as an
ordinary variable `xn`, so the table must name every declared function for the listing to
read well; the printed text is still an exact rendering of the term.
-/
import SoCal.StaticDefs

namespace SoCal.Exec.Pretty

open SoCal

/-- The name tables of a listing. -/
structure Names where
  tys : List (ℕ × String)
  cons : List (ℕ × String)
  vars : List (ℕ × String)

variable (nm : Names)

def name (tbl : List (ℕ × String)) (pre : String) (i : ℕ) : String :=
  (tbl.lookup i).getD (pre ++ toString i)

def ty (τ : Ty) : String := name nm.tys "T" τ.id
def con (K : Con) : String := name nm.cons "K" K.id
def var (x : Var) : String := name nm.vars "x" x.id
def atom (a : Atom) : String := "L" ++ toString a.id
def region (R : Region) : String := "R" ++ toString R.id

def key (κ : Key) : String := "(" ++ con nm κ.con ++ "," ++ toString κ.idx ++ ")"

def pos (ρ : Pos) : String :=
  match ρ.path with
  | [] => region ρ.region
  | π => "{" ++ region ρ.region ++ String.join (π.map fun κ => "." ++ key nm κ) ++ "}"

def loc (l : Loc) : String := atom l.atom ++ "^" ++ pos nm l.pos

def lty (t : LTy) : String := ty nm t.ty ++ "@" ++ loc nm t.loc

def locExpr : LocExpr → String
  | .start R τ => "start " ++ region R ++ " : " ++ ty nm τ
  | .advTags l K => "advanceTags " ++ loc nm l ++ " for " ++ con nm K
  | .after t => "after " ++ lty nm t
  | .advField l K j t => "advanceField " ++ loc nm l ++ " " ++ key nm ⟨K, j⟩ ++ " beyond " ++ lty nm t

def val : Val → String
  | .var x => var nm x
  | .locval l => "locval(" ++ loc nm l ++ ")"

def commas (xs : List String) : String := ", ".intercalate xs

def indent (k : ℕ) (ls : List String) : List String :=
  ls.map fun s => String.ofList (List.replicate k ' ') ++ s

mutual
/-- The lines of an expression. -/
def expr : Expr → List String
  | .val v => [val nm v]
  | .app f locs vs =>
    [var nm f ++ " [" ++ commas (locs.map (loc nm)) ++ "] [" ++ commas (vs.map (val nm)) ++ "]"]
  | .datacon K l vs => [con nm K ++ " " ++ loc nm l ++ " [" ++ commas (vs.map (val nm)) ++ "]"]
  | .letE x t e₁ e₂ =>
    match expr e₁ with
    | [s] => ("let " ++ var nm x ++ " : " ++ lty nm t ++ " = " ++ s ++ " in") :: expr e₂
    | ls => ["let " ++ var nm x ++ " : " ++ lty nm t ++ " ="] ++ indent 2 ls ++ ["in"] ++ expr e₂
  | .letloc l le e => ("letloc " ++ loc nm l ++ " = " ++ locExpr nm le ++ " in") :: expr e
  | .letregion R τ e => ("letregion " ++ region R ++ " : " ++ ty nm τ ++ " in") :: expr e
  | .case v ps => ("case " ++ val nm v ++ " of") :: clauses true ps
/-- The lines of a `case`'s clauses. -/
def clauses (first : Bool) : List Pat → List String
  | [] => []
  | .mk K bs e :: ps =>
    let head := (if first then "  " else "| ") ++ con nm K ++
      (if bs.isEmpty then "" else
        " (" ++ commas (bs.map fun b => var nm b.1 ++ " : " ++ lty nm b.2) ++ ")") ++ " ->"
    (match expr e with
     | [s] => [head ++ " " ++ s]
     | ls => head :: indent 4 ls) ++ clauses false ps
end

def scheme (ts : Scheme) : String :=
  "forall " ++ commas (ts.quant.map fun q => loc nm (Loc.root q.1 q.2)) ++ ". " ++
    " -> ".intercalate ((ts.args ++ [ts.res]).map (lty nm))

def dataDecl (d : DataDecl) : String :=
  "data " ++ ty nm d.name ++ " = " ++
    " | ".intercalate (d.ctors.map fun c => " ".intercalate (con nm c.1 :: c.2.map (ty nm)))

def funDecl (fd : FunDecl) : List String :=
  [var nm fd.name ++ " : " ++ scheme nm fd.scheme ++ " ;",
   " ".intercalate (var nm fd.name :: fd.params.map (var nm)) ++ " ="] ++ indent 2 (expr nm fd.body)

/-- The listing of a program at bootstrap data `b`. -/
def program (P : Program) (b : Boot) : String :=
  "\n".intercalate (P.decls.map (dataDecl nm) ++ P.funs.flatMap (funDecl nm) ++
    ["bootstrap (" ++ region b.R ++ ", " ++ atom b.L ++ ", " ++ ty nm b.τ ++ ")", "main"] ++
    indent 2 (expr nm P.main))

end SoCal.Exec.Pretty
