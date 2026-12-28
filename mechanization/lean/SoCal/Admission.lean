/-
def:admitted, the source-admission predicate `Admitted P b`: the hypotheses of
thm:type-safety about a program `P` and bootstrap data `b` (consistent region
annotations, declared annotations, def:singlybound, and a T-Program
derivation), read with the typing judgment `HasType` and with `B(P;b)`, which
has no `letregion` family.
-/
import SoCal.StaticDefs

namespace SoCal

/-- T-Program derives `⊢prog` at `Θ_{P;b}`, with `b`'s bootstrap region and
atom, for some outputs and some located type. -/
def Typable (P : Program) (b : Boot) : Prop :=
  ∃ (A' : AEnv) (N' U' : LocSet) (t : LTy), Nonempty (ProgType (programTheta P b) P b.R b.L A' N' U' t)

/-- The source-admission predicate of the extension. -/
def Admitted (P : Program) (b : Boot) : Prop :=
  ConsistentAnnotations P b ∧ DeclaredAnnotations P b ∧ SinglyBound P.main P.funs b.L b.R ∧ Typable P b

end SoCal
