# X01 CaseNonValueScrutinee

**ID**: X01

**Classification**: illustration (no checked claim; not counted as a proved example). The phrase is outside the grammar, so there is nothing to typecheck.

**Purpose and features**

The scrutinee of a `case` must be a value. gr:termgrammar writes `case v of pat⃗` with `v ::= x | locval(L^ρ)`, and the Lean encoding follows it: `Expr.case (v : Val) (pats : List Pat)` (`mechanization/lean/SoCal/Syntax.lean`), so a `case` whose scrutinee is a constructor application (or any other expression) cannot even be written as a Lean term of type `Expr`. The rules rely on this. T-Case types the scrutinee by T-Var or T-Concrete-Loc with unchanged environments (its premise `Dv` has output `A, N, U` equal to its input), and D-Case reads the scrutinee's cursor from the location map, which needs a location value. The evaluation contexts (gr:evalctx, `Ctx`) have no `case` frame, so no rule would evaluate a non-value scrutinee first.

**Program** (not in the grammar)

```
data U = MkU
bootstrap (R, L, U)
main case (MkU L^R []) of
       MkU -> ...
```

The expressible form binds the scrutinee first:

```
main let y : U@L^R = MkU L^R [] in
     case y of
       MkU -> y
```

Names: type `U`, constructor `MkU`, atom `L`, region `R`, variable `y` (no Lean encoding).

**Gibbon inspiration**: none.

**Expected result or rejection**

Not a program: rejected by the grammar (gr:termgrammar), before typing. The `let`-bound form above is an ordinary legal shape (compare the witness's Program 2, `SoCal.Witness.P2`, generated from L03's program file and used by `SoCal.Adequacy.Witness`).

**Lean**

None. The relevant definition is `SoCal.Expr.case : Val → List Pat → Expr` in `mechanization/lean/SoCal/Syntax.lean`.

**Correspondence**: not applicable (no Lean term).
