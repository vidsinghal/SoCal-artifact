# X02 GibbonSumList

**ID**: X02

**Classification**: illustration (no checked claim; not counted as a proved example). It shows what of a Gibbon program SoCal cannot express, and what skeleton remains.

**Purpose and features**

Gibbon's `sum-list` (below) folds a list of machine integers with `+`. SoCal has no integers, no arithmetic, no conditionals, and no scalar results. Every value is a datatype value serialized in a region, and every function writes its result at a location its scheme quantifies. This illustration names each construct that has no SoCal counterpart and gives the datatype-and-location skeleton that remains.

**Program**

The Gibbon source, from `gibbon-compiler/examples/test29a_list.gib` in the [Gibbon compiler repository](https://github.com/gibbon-compiler/gibbon). It is the work of the Gibbon authors, quoted for comparison, and is not covered by this repository's licenses:

```
(data List [Nil] [Cons Int List])
(define (sum-list [xs : List]) : Int
  (case xs
    [(Nil) 0]
    [(Cons y ys) (+ y (sum-list ys))]))
(let ([xs : List (Cons 1 (Cons 2 (Cons 3 (Nil))))])
  (sum-list xs))
```

What SoCal cannot express:

| Gibbon | why not in SoCal |
|---|---|
| field `Int` of `Cons` | only declared datatypes are types (gr:datadecl); there is no primitive scalar type |
| literals `0`, `1`, `2`, `3` | no literals; values are variables or location values |
| `(+ y …)` | no primitive operations |
| result type `Int` | a function's result is a located datatype `τ@L^R` written at its last quantified location (T-FunctionDef, `Scheme.Shaped`) |
| (elsewhere in Gibbon: `if`, comparisons) | no conditionals; `case` on a constructor tag is the only branching |

The skeleton that remains: drop the `Int` field, so `List` becomes `data List = Nil | Cons List`, isomorphic to unary `Nat`. `sum-list` then becomes a traversal that writes one `S` per `Cons` cell, i.e. it computes the length (the sum of a list of ones). This is exactly the shape of the proved legal example L12 (`CopyNat`, `mechanization/lean/SoCal/Examples/Legal/L12_CopyNat.lean`), with `List`/`Nil`/`Cons` for `Nat`/`Z`/`S`:

```
data List = Nil | Cons List
data Nat  = Z | S Nat
len : forall L1^R1, L0^R0. List@L1^R1 -> Nat@L0^R0 ;
len x = case x of
          Nil -> Z L0^R0 []
        | Cons (y : List@L2^R1) -> letloc L3^R0 = advanceTags L0^R0 for S in
                                   let z : Nat@L3^R0 = len [L2^R1, L3^R0] [y] in
                                   S L0^R0 [z]
bootstrap (R, L, Nat)
main letregion R2 : List in
     letloc L5^R2 = start R2 : List in
     ... build Cons (Cons (Cons Nil)) at L5^R2 with advanceTags chains ...
     len [L5^R2, L^R] [xs]
```

This sketch is NOT checked. It differs from L12 in that the input and output types differ (`List` in, `Nat` out), which L12 does not exercise. A closer rendering of the sum, with unary naturals as elements (`data List = Nil | Cons Nat List`, where `Nat` is a factored field at the child position `R.(Cons,1)`), would need unary addition written as a traversal that copies `y`'s `S` cells and then writes the sum of `ys` at the tail. That is plausibly expressible, since fields factored to another type and cross-function recursion are both in the grammar, but it is not attempted here.

Names: illustrative only (no Lean encoding).

**Gibbon inspiration**: `examples/test29a_list.gib` in the Gibbon compiler repository (`sum-list`); the integers, literals, `+` and the scalar result are dropped as described.

**Expected result or rejection**

None claimed. The Gibbon program is not a SoCal program (its declarations name `Int`, which no declaration declares, so `⊢data` item 2 would fail, as in I21, and its terms use literals and `+`, which are outside the grammar). The skeleton is expected to be legal by analogy with L12, but that is not proved.

**Lean**

None.

**Correspondence**: not applicable (no Lean term).
