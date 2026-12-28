/-
Type safety: lem:preservation-compose and lem:type-safety-general.
thm:type-safety, which adds lem:initial-cfgwf, is in `SoCal/Results/InitialCfg.lean`.
-/
import SoCal.Skeleton.Core
import SoCal.Results.Progress

namespace SoCal

variable {DD : Decls} {FD : List FunDecl}

/-- lem:preservation-compose (Multistep preservation). -/
theorem lem_preservation_compose (b : Boot) {Θ₀ : Theta} {S₀ : Store} {M₀ : MEnv} {e₀ : Expr} {τ : Ty}
    (h : CfgWF DD FD Θ₀ b S₀ M₀ e₀ τ) {Θn : Theta} {Sn : Store} {Mn : MEnv} {en : Expr}
    (hs : MultiStep DD FD Θ₀ S₀ M₀ e₀ Θn Sn Mn en) :
    Theta.Ext Θ₀ Θn ∧ CfgWF DD FD Θn b Sn Mn en τ := by
  induction hs with
  | refl => exact ⟨fun _ _ h => h, h⟩
  | step Θ S M e Θ₁ S₁ M₁ e₁ Θ₂ S₂ M₂ e₂ st _ ih =>
    obtain ⟨hext₁, h₁⟩ := thm_preservation b h st
    obtain ⟨hext₂, h₂⟩ := ih h₁
    exact ⟨fun R τ' hR => hext₂ R τ' (hext₁ R τ' hR), h₂⟩

/-- lem:type-safety-general (Type safety, general). -/
theorem lem_type_safety_general (b : Boot) {Θ₀ : Theta} {S₀ : Store} {M₀ : MEnv} {e₀ : Expr} {τ : Ty}
    (h : CfgWF DD FD Θ₀ b S₀ M₀ e₀ τ) {Θk : Theta} {Sk : Store} {Mk : MEnv} {ek : Expr}
    (hs : MultiStep DD FD Θ₀ S₀ M₀ e₀ Θk Sk Mk ek) :
    Theta.Ext Θ₀ Θk ∧ CfgWF DD FD Θk b Sk Mk ek τ ∧
      (ek.IsVal ∨ ∃ (Θk₁ : Theta) (Sk₁ : Store) (Mk₁ : MEnv) (ek₁ : Expr),
        Theta.Ext Θk Θk₁ ∧ Nonempty (Step DD FD Θk Sk Mk ek Θk₁ Sk₁ Mk₁ ek₁)) := by
  obtain ⟨hext, hk⟩ := lem_preservation_compose b h hs
  exact ⟨hext, hk, thm_progress b hk⟩

end SoCal
