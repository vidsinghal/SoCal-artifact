/-
The axiom check of the mechanization.

Every declaration of every `SoCal` module is checked: the axioms it depends on,
transitively, must be among Lean's three standard axioms. `sorry` shows up as `sorryAx`,
`native_decide` as `Lean.ofReduceBool`, and an `axiom` declared in the
development as itself, so each of these fails the check.
-/
import SoCal.Index

open Lean Elab Command

/-- Lean's standard axioms, the only ones the development may depend on. -/
def socalAllowedAxioms : List Name := [``propext, ``Quot.sound, ``Classical.choice]

elab "#socal_axiom_check" : command => do
  let env ← getEnv
  let mut bad : Array (Name × Name) := #[]
  let mut count : Nat := 0
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let some mod := env.header.moduleNames[idx.toNat]? | continue
    unless (`SoCal).isPrefixOf mod do continue
    count := count + 1
    let axs ← liftCoreM (collectAxioms n)
    for a in axs do
      unless socalAllowedAxioms.contains a do bad := bad.push (n, a)
  if bad.isEmpty then
    logInfo m!"socal axiom check: {count} declarations, only {socalAllowedAxioms}"
  else
    throwError m!"socal axiom check FAILED: {bad.size} (declaration, axiom) pairs outside \
      {socalAllowedAxioms}: {bad.toList}"

#socal_axiom_check
