/-
I34 (illegal source program, region-allocation extension): a value located
in a local region escapes its scope.

Listing: generated on its page from `mechanization/examples/programs/I34.program.json`
(atom `L5` = `aL5`; regions `R, R2` = `rR, rR2`). The program data `main`, `P`, `b`
are generated into `SoCal.Examples.Programs.I34`, with the symbols and `decls` of `Region.Common`.

Classification: rejected by typing. The `letregion`'s result `Z L5^R2 []` is
located at `L5^R2`, in the scope's own region. Proved: `no_derivation`: at every
`Θ`, every input environments and every outputs and located type, the main
expression has no derivation; the proof contradicts T-LetRegion's
`R ≠ R'` (`hne`, "the result lies outside `R`"): T-LetLoc-Start and
T-DataConstructor force the located type to be `Nat@L5^R2`. (T-LetLoc-Start's
`hres` fails at that located type as well; the proof does not use it.) Hence `rejected :
¬ Typable P b`.
-/
import SoCal.Examples.Region.Common
import SoCal.Examples.Programs.I34

set_option autoImplicit false

namespace SoCal.Examples.Illegal.I34

open SoCal SoCal.Examples.Region

/-- No derivation at any `Θ` and any components: T-LetRegion's `hne` fails. -/
theorem no_derivation {FD : List FunDecl} {Θ : Theta} {Γ : TEnv} {Sg : LocSet} {C : CEnv}
    {A : AEnv} {N U : LocSet} {A' : AEnv} {N' U' : LocSet} {t : LTy} :
    HasType decls FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', main, t⟩ → False := by
  intro D
  cases D with
  | tRegion _ _ _ _ _ _ _ _ _ _ _ _ _ hdom hfresh D hne hNR hUR =>
  cases D with
  | tStart _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA hτ hfresh' hN'' hres D =>
  cases D with
  | tData => simp [Loc.root] at hne

/-- `P` is rejected: T-Program's main premise has no derivation (T-LetRegion's `hne`). -/
theorem rejected : ¬ Typable P b := by
  rintro ⟨A', N', U', t, ⟨D⟩⟩
  cases D with
  | tProg τR hwf hfuns hn hl hR D hd hr => exact no_derivation D

end SoCal.Examples.Illegal.I34
