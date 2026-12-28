/-
The exported type-safety theorem, instantiated from the source-admission
predicate `Admitted` (`SoCal.Admission`) of the example collection.

Kept apart from `SoCal.Examples.Common` so that the typing and run parts of the
examples compile independently of the safety development
(`SoCal.Results.InitialCfg`). `Admitted.safe` adds no hypothesis: the zero
cursor comes from `zeroCursor_exists`.
-/
import SoCal.Examples.Common
import SoCal.Results.InitialCfg

namespace SoCal.Examples

open SoCal

/-- Type safety for an admitted program: there is the zero cursor `c₀` of
`τ_b`, and every configuration reached from `⟨Θ_{P;b}; ε; {L^R ↦ c₀}; e₀⟩`
has a region typing environment extending `Θ_{P;b}`, is well typed at the main expression's datatype `τ`, and is
a value or steps. This is `thm_type_safety` with its hypotheses read off
`Admitted`, and the zero cursor from `zeroCursor_exists`. -/
theorem _root_.SoCal.Admitted.safe {P : Program} {b : Boot} (h : Admitted P b) :
    ∃ (τ : Ty) (c₀ : Cursor), IsZeroCursor P.decls b.τ c₀ ∧
      ∀ {Θk : Theta} {Sk : Store} {Mk : MEnv} {ek : Expr},
        MultiStep P.decls P.funs (programTheta P b) [] (initM b c₀) P.main Θk Sk Mk ek →
        Theta.Ext (programTheta P b) Θk ∧ CfgWF P.decls P.funs Θk b Sk Mk ek τ ∧
          (ek.IsVal ∨ ∃ (Θk₁ : Theta) (Sk₁ : Store) (Mk₁ : MEnv) (ek₁ : Expr),
            Theta.Ext Θk Θk₁ ∧ Nonempty (Step P.decls P.funs Θk Sk Mk ek Θk₁ Sk₁ Mk₁ ek₁)) := by
  obtain ⟨hcons, hdecl, hsb, A', N', U', ⟨τ, lres⟩, ⟨Dp⟩⟩ := h
  obtain ⟨c₀, hc₀⟩ := zeroCursor_exists (SoCal.Typable.wfDecl ⟨A', N', U', _, ⟨Dp⟩⟩) b.τ
  exact ⟨τ, c₀, hc₀, fun hs => thm_type_safety hcons hdecl hsb Dp hc₀ hs⟩

/-- The initial configuration of an admitted program is well formed
(lem:initial-cfgwf), at every zero cursor of `τ_b`. -/
theorem _root_.SoCal.Admitted.initial {P : Program} {b : Boot} (h : Admitted P b) {c₀ : Cursor}
    (hc₀ : IsZeroCursor P.decls b.τ c₀) :
    ∃ τ : Ty, CfgWF P.decls P.funs (programTheta P b) b [] (initM b c₀) P.main τ := by
  obtain ⟨hcons, hdecl, hsb, A', N', U', ⟨τ, lres⟩, ⟨Dp⟩⟩ := h
  exact ⟨τ, (lem_initial_cfgwf hcons hdecl hsb Dp hc₀).1⟩

end SoCal.Examples
