/-
I37 (illegal source program, region-allocation extension): a local region's
location is started and never written.

Listing: generated on its page from `mechanization/examples/programs/I37.program.json`
(atoms `L, L5` = `aL, aL5`; regions `R, R2` = `rR, rR2`). The program data `main`, `P`, `b`
are generated into `SoCal.Examples.Programs.I37`, with the symbols and `decls` of `Region.Common`.

Classification: rejected by typing. `L5^R2` stays pending. Proved:
`no_derivation`: at every `Θ` and every components, no derivation of the main
expression; the premise that fails is T-LetLoc-Start's `L5^R2 ∉ N''` (`hN''`),
inside the body (T-LetRegion's no-pending premise `hNR` is false too; it is not used). Hence
`rejected : ¬ Typable P b`.
-/
import SoCal.Examples.Region.Common
import SoCal.Examples.Programs.I37

set_option autoImplicit false

namespace SoCal.Examples.Illegal.I37

open SoCal SoCal.Examples.Region

/-- No derivation at any `Θ` and any components: T-LetLoc-Start's `hN''` fails. -/
theorem no_derivation {FD : List FunDecl} {Θ : Theta} {Γ : TEnv} {Sg : LocSet} {C : CEnv}
    {A : AEnv} {N U : LocSet} {A' : AEnv} {N' U' : LocSet} {t : LTy} :
    HasType decls FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', main, t⟩ → False := by
  intro D
  cases D with
  | tRegion _ _ _ _ _ _ _ _ _ _ _ _ _ hdom hfresh D hne hNR hUR =>
  cases D with
  | tStart _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA hτ hfresh' hN'' hres D =>
  cases D with
  | tData =>
    apply hN''
    simp [rootFamily, Loc.root, aL, aL5, rR, rR2]

theorem rejected : ¬ Typable P b := by
  rintro ⟨A', N', U', t, ⟨D⟩⟩
  cases D with
  | tProg τR hwf hfuns hn hl hR D hd hr => exact no_derivation D

end SoCal.Examples.Illegal.I37
