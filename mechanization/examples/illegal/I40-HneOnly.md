# I40 HneOnly

**ID**: I40

**Classification**: premise independence (a derivation, not a rejected program).
At one T-LetRegion instance, every premise except `R ≠ R'` (`hne`) holds, and the
result location lies in the local region (`hne_only`). This is a
region-allocation extension example.

**Purpose and features**

The example shows that T-LetRegion's premise `R ≠ R'` is not implied by its
other premises. Without `R ≠ R'`, a factored field of a value built in a local
region could be returned out of that region's scope.

The body is L26's, with one change: the continuation after `MkBox` returns the
factored field `p : P@L7^{R3.(MkBox,1)}` instead of the box. That location
lies in `R3`.

At L26's letregion inputs, the premises other than `R ≠ R'` all hold:
- `Θ(R3)` is undefined.
- The freshness premise holds.
- The body is derivable at `Θ[R3 ↦ Box]`.
- No pending location at `R3` survives.
- Every consumable location at `R3` is a root.

The annotation (`Box`) differs from the result type (`P`), which the rule allows.

The other binders do not exclude this result. A factored field carries the root
atom `L7`, and no `letloc` binds a location at that field position.

Features: T-LetRegion's `hne`, factored fields, and annotation types independent
of result types.

**Program fragment**

```
letregion R3 : Box in                       -- the instance examined
  letloc L7^{R3} = start R3 : Box in
  let p : P@L7^{R3.(MkBox,1)} = MkP L7^{R3.(MkBox,1)} [] in
  letloc L8^{R3.ε} = advanceField(L7^{R3.ε}, MkBox, 1, P@L7^{R3.(MkBox,1)}) in
  let bx : Box@L7^{R3} = MkBox L7^{R3} [p] in
  p                                         -- result at L7^{R3.(MkBox,1)}, in R3
```

**Scope of the claim**

The claim is about one rule instance. As a whole program, the same body under a
`let` would also fail global binder uniqueness, as I12 does. Whether `R ≠ R'` is
ever the only failing premise of a whole source program is not established.

**Lean**

`SoCal/Examples/Region/I40_HneOnly.lean`, theorem
`SoCal.Examples.Legal.L26.I40.hne_only`. The file is nested in L26's namespace
and reuses L26's declarations. Its axioms are `propext`, `Classical.choice` and
`Quot.sound`.
