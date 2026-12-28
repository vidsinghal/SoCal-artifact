/-
I01 (illegal: `¬ Typable`, at every bootstrap): one destination written twice.

Purpose. The first write `MkU L^R []` is T-DataConstructor at `L^R`; its output
pending set is `N ∖ {L^R} ∖ …`, and T-Let hands that output to the
continuation. The second write `MkU L^R []` at the same destination then fails
T-DataConstructor's premise `L^ρ ∈ N`: the destination is no longer pending.
The failure does not depend on the bootstrap or on any environment: no
judgment of any environments, output triple and located type types the main
expression (`untypable`).

Listing: generated on its page from `mechanization/examples/programs/I01.program.json` (type `U` = `tU`; constructor `MkU` = `kMkU`; atom `L` = `aL`; region
`R` = `rR`; variable `a` = `va`). The program data are generated into `SoCal.Examples.Programs.I01`.

Pairs with legal L01 (`main MkU L^R []`): declarations, bootstrap and names
are identical; the one change is that L01's write is preceded by the same
write, bound by a `let`.

Classification: illegal, `¬ Typable P b` (T-DataConstructor, premise
`L^ρ ∈ N`, at the second write). Proved for every environment (`untypable`),
hence at every bootstrap (`rejected_all`).
-/
import SoCal.Examples.Common
import SoCal.Examples.Programs.I01

namespace SoCal.Examples.Illegal.I01

open SoCal SoCal.Examples

/-- Inversion of T-DataConstructor (the only rule concluding at a constructor
application): the located type is at the destination, the destination is
pending in the input `N` and not pending in the output `N'`, and the field
count matches a declared constructor entry at the destination's type. -/
theorem datacon_inv {DD : Decls} {FD : List FunDecl} {Θ : Theta} {J : Judg}
    (D : HasType DD FD Θ J) {K : Con} {l : Loc} {vs : List Val} (he : J.e = .datacon K l vs) :
    J.t.loc = l ∧ l ∈ J.N ∧ l ∉ J.N' ∧
      ∃ τ τs, InCtors DD τ K τs ∧ vs.length = τs.length ∧ J.t.ty = τ ∧
        ∃ τR, Θ l.pos.region = some τR ∧ TypeAt DD τR l.pos.path τ := by
  cases D with
  | tData _ _ _ _ _ _ _ _ _ _ τ τR τs _ _ _ hK hR hτ hn _ _ _ _ hN =>
    cases he
    exact ⟨rfl, hN, by simp, τ, τs, hK, hn, rfl, τR, hR, hτ⟩
  | _ => cases he

/-- No judgment types the main expression, at any declarations, function
declarations, `Θ`, input environments, outputs and located type: T-Let's first
premise (the first write) outputs a pending set without `L^R`, which is the
second premise's input, where T-DataConstructor asks `L^R ∈ N`. -/
theorem untypable {DD : Decls} {FD : List FunDecl} {Θ : Theta} {Γ : TEnv} {Sg : LocSet}
    {C : CEnv} {A A' : AEnv} {N U N' U' : LocSet} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', main, t⟩) : False := by
  cases D with
  | tLet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₁ D₂ =>
    exact (datacon_inv D₁ rfl).2.2.1 (datacon_inv D₂ rfl).2.1

/-- No T-Program derivation exists at any bootstrap data. -/
theorem rejected_all : ∀ b : Boot, ¬ Typable P b := by
  intro b h
  obtain ⟨_, _, _, _, _, _, ⟨D⟩⟩ := h.main
  exact untypable D

/-- No T-Program derivation exists at `b`, for any output triple and located
type. -/
theorem rejected : ¬ Typable P b := rejected_all b

end SoCal.Examples.Illegal.I01
