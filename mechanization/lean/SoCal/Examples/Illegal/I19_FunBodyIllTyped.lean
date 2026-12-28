/-
I19 (illegal: `¬ Typable P b`, through T-FunctionDef): a declaration whose body
writes its result at the wrong location.

Purpose. T-FunctionDef types a declaration's body at the scheme's result
located type `τ@L^R`. This program is L09 (`Call`) with `f`'s clause writing
`MkU` at the argument's location `L1^{R1}` instead of the output `L0^{R0}`;
T-DataConstructor types `MkU L1^{R1} []` only at `U@L1^{R1}`, and the clause,
the `case` and so the body are typed at the one located type of their
conclusion. The main expression is L09's verbatim.

Listing: generated on its page from `mechanization/examples/programs/I19.program.json` ((type `U` = `tU`; constructor `MkU` = `kMkU`; atoms `L` = `aL`,
`L1` = `aL1`, `L0` = `aL0`, `L5` = `aL5`; regions `R` = `rR`, `R1` = `rR1`,
`R0` = `rR0`, `R2` = `rR2`; variables `x` = `vx`, `a` = `va`, `f` = `vf`). The program data are generated into `SoCal.Examples.Programs.I19`.

Classification: illegal, `¬ Typable P b`, for every output triple and located
type, through T-Program's premise `⊢fun f` (`Typable.funOk`).
`body_untypable` proves more: `f`'s body has no derivation at the located type
`U@L0^{R0}` at any `Θ`, any input environments and any outputs `A'; N'; U'`
(T-Case, T-Pattern and T-DataConstructor fix the located type to
`U@L1^{R1}`), so `⊢fun f` has no derivation at any `Θ` (`no_funOk`).
-/
import SoCal.Examples.Common
import SoCal.Examples.Programs.I19

namespace SoCal.Examples.Illegal.I19

open SoCal SoCal.Examples

/-! ### Inversion of the typing rules the rejection descends through

Each lemma reads the premises of the one rule whose conclusion has the given
subject form. The judgment is a variable, so `cases` needs no unification of
environments. -/

section inv
variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- Inversion of T-DataConstructor: `(K τs) ∈ Ctors(τ)`, the located type
`τ@L^ρ`, the destination is no longer pending in the output `N'`, and the
field-chain premises `C(L_j) = advanceField L_{j-1} (K,j) beyond …`. -/
theorem inv_data {J : Judg} (D : HasType DD FD Θ J) {K : Con} {L : Atom} {ρ : Pos} {vs : List Val}
    (he : J.e = .datacon K ⟨L, ρ⟩ vs) :
    ∃ (τ : Ty) (τs : List Ty) (ls : ℕ → Atom), InCtors DD τ K τs ∧ J.t = ⟨τ, ⟨L, ρ⟩⟩ ∧
      (⟨L, ρ⟩ : Loc) ∉ J.N' ∧
      ∀ j, 1 ≤ j → j ≤ numFactored τs τ → ∀ τj, τs[j - 1]? = some τj →
        J.C ⟨ls j, ρ⟩ = some (.advField ⟨ls (j - 1), ρ⟩ K j ⟨τj, ⟨L, ρ.child ⟨K, j⟩⟩⟩) := by
  cases D <;> simp at he
  obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := he
  exact ⟨_, _, _, by assumption, rfl, by simp, by assumption⟩

/-- Inversion of T-Case: every clause premise, at the conclusion's outputs and
located type. -/
theorem inv_case {J : Judg} (D : HasType DD FD Θ J) {v : Val} {pats : List Pat}
    (he : J.e = .case v pats) :
    ∃ (τs'' : Ty) (ls : Loc), ∀ i : Fin pats.length,
      Nonempty (PatType DD FD Θ ⟨⟨τs'', ls⟩, J.Γ, J.Sg, J.C, J.A, J.N, J.U, J.A', J.N', J.U',
        pats[i], J.t⟩) := by
  cases D <;> simp at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨_, _, fun i => ⟨by rename_i Dpat; exact Dpat i⟩⟩

/-- Inversion of T-Pattern: the clause body premise, at the clause judgment's
outputs and located type. -/
theorem inv_pat {J : PJudg} (D : PatType DD FD Θ J) {K : Con} {bs : List (Var × LTy)} {e : Expr}
    (he : J.pat = .mk K bs e) :
    Nonempty (HasType DD FD Θ ⟨TEnv.extend J.Γ bs, J.Sg ∪ {l | ∃ b ∈ bs, b.2.loc = l}, J.C, J.A,
      J.N, J.U, J.A', J.N', J.U', e, J.t⟩) := by
  cases D; simp at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  exact ⟨by assumption⟩

end inv

/-- `f`'s body has no derivation at the scheme's result `U@L0^{R0}`, at any
region typing environment, input environments and outputs. -/
theorem body_untypable (Θ : Theta) (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv)
    (N U : LocSet) (A' : AEnv) (N' U' : LocSet) :
    IsEmpty (HasType P.decls P.funs Θ ⟨Γ, Sg, C, A, N, U, A', N', U', fdF.body, fdF.scheme.res⟩) := by
  refine ⟨fun D => ?_⟩
  obtain ⟨_, _, hpats⟩ := inv_case D rfl
  obtain ⟨Dp⟩ := hpats ⟨0, by simp⟩
  obtain ⟨Db⟩ := inv_pat Dp rfl
  obtain ⟨_, _, _, -, ht, -⟩ := inv_data Db (L := aL1) (ρ := ⟨rR1, []⟩) rfl
  simp [fdF, schemeF, Loc.root, aL0, aL1] at ht

/-- T-FunctionDef has no derivation for `f`, at any `Θ`. -/
theorem no_funOk (Θ : Theta) : IsEmpty (FunOk P.decls P.funs Θ fdF) := by
  refine ⟨fun F => ?_⟩
  cases F with
  | tFun _ _ _ _ _ D _ _ _ => exact (body_untypable _ _ _ _ _ _ _ _ _ _).false D

/-- No T-Program derivation exists: T-Program asks `⊢fun f`. -/
theorem rejected : ¬ Typable P b := by
  intro h
  obtain ⟨F⟩ := h.funOk fdF (by simp [P])
  exact (no_funOk _).false F

end SoCal.Examples.Illegal.I19
