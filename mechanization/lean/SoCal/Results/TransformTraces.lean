/-
What the transformations keep: clause-completeness, the trace keys and
`MustAgree`.

Each transformation lemma builds its derivation from the given one with a
keyed shape (`DNode.ShapeK`), so it keeps clause-completeness (the shape) and,
where keys are kept (`f = id`), the trace skeleton, `W`, `W_all`, `FirstRead`
and `MustAgree` (`HasType.traceKeys_id`). These are the facts
lem:clause-complete-stable states and lem:preservation-ap's agreement
paragraph reads for weakening, strengthening, variable renaming and value
substitution.
-/
import SoCal.Results.TraceKeys
import SoCal.Results.SubstVal
import SoCal.Results.WeakenGS

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- What a keyed shape under `id` keeps. -/
structure KeepsKeys {J J' : Judg} (D : HasType DD FD Θ J) (D' : HasType DD FD Θ J') : Prop where
  cc : D.ClauseComplete → D'.ClauseComplete
  W : tracesW D'.traces = tracesW D.traces
  Wall : tracesWall D'.traces = tracesWall D.traces
  firstRead : tracesFirstRead D'.traces = tracesFirstRead D.traces
  mustAgree : D'.mustAgree = D.mustAgree

theorem DNode.ShapeK.keepsKeys {J J' : Judg} {D : HasType DD FD Θ J} {D' : HasType DD FD Θ J'}
    (h : DNode.ShapeK id (DNode.e _ J D) (DNode.e _ J' D')) : KeepsKeys D D' := by
  obtain ⟨-, hW, hWa, hF, hM⟩ := D.traceKeys_id D' h
  exact ⟨fun hcc => HasType.cc_of_shape h.shape hcc, hW, hWa, hF, hM⟩

/-- lem:weaken-u, with what it keeps. -/
theorem lem_weaken_u_keeps {J : Judg} (D : HasType DD FD Θ J) (V : LocSet)
    (hav : ∀ l ∈ V, l.Avoids J.e) (hdisj : V ∩ D.consumed = ∅) :
    ∃ D' : HasType DD FD Θ ⟨J.Γ, J.Sg, J.C, J.A, J.N, J.U ∪ V, J.A', J.N', J.U' ∪ V, J.e, J.t⟩,
      DNode.ShapeK id (DNode.e _ J D) (DNode.e _ _ D') ∧ KeepsKeys D D' :=
  let ⟨D', h⟩ := D.weakenU_shape V hav hdisj; ⟨D', h, h.keepsKeys⟩

/-- lem:strengthen-a, with what it keeps. -/
theorem lem_strengthen_a_keeps {J : Judg} (D : HasType DD FD Θ J) (R : Region)
    (hR : R ∉ J.e.regions) :
    ∃ D' : HasType DD FD Θ ⟨J.Γ, J.Sg, J.C, J.A.remove R, J.N, J.U, J.A'.remove R, J.N', J.U', J.e, J.t⟩,
      DNode.ShapeK id (DNode.e _ J D) (DNode.e _ _ D') ∧ KeepsKeys D D' :=
  let ⟨D', h⟩ := D.strengthenA_shape R hR; ⟨D', h, h.keepsKeys⟩

/-- lem:rename-var, with what it keeps. -/
theorem lem_rename_var_keeps {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {A' : AEnv} {N' U' : LocSet} {x : Var} {t₁ : LTy} {e : Expr} {t : LTy}
    (D : HasType DD FD Θ ⟨Function.update Γ x (some t₁), Sg, C, A, N, U, A', N', U', e, t⟩)
    (x' : Var) (hx' : x' ∉ e.allVars) (hΓ : LocsIn Γ Sg) (ht₁ : t₁.loc ∈ Sg) :
    ∃ D' : HasType DD FD Θ
      ⟨Function.update Γ x' (some t₁), Sg, C, A, N, U, A', N', U', e.subst1 x (.var x'), t⟩,
      DNode.ShapeK id (DNode.e _ _ D) (DNode.e _ _ D') ∧ KeepsKeys D D' :=
  let ⟨D', h⟩ := lem_rename_var_shape D x' hx' hΓ ht₁; ⟨D', h, h.keepsKeys⟩

/-- lem:subst-val, with what it keeps: the value's leaf contributes no key. -/
theorem lem_subst_val_keeps {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {A' : AEnv} {N' U' : LocSet} {x : Var} {τ₁ : Ty} {l₁ : Loc} {e : Expr} {t : LTy} {v : Val}
    (D : HasType DD FD Θ ⟨Function.update Γ x (some ⟨τ₁, l₁⟩), Sg, C, A, N, U, A', N', U', e, t⟩)
    (Dv : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A, N, U, .val v, ⟨τ₁, l₁⟩⟩)
    (hΓ : LocsIn Γ Sg) :
    ∃ D' : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', e.subst1 x v, t⟩,
      DNode.ShapeK id (DNode.e _ _ D) (DNode.e _ _ D') ∧ KeepsKeys D D' :=
  let ⟨D', h⟩ := lem_subst_val_shape D Dv hΓ; ⟨D', h, h.keepsKeys⟩

/-- lem:weaken-gs, with what it keeps. -/
theorem lem_weaken_gs_keeps {Γ Γ₁ : TEnv} {Sg Sg₁ : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {A' : AEnv} {N' U' : LocSet} {e : Expr} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', e, t⟩)
    (hΓ : ∀ x t, Γ x = some t → Γ₁ x = some t) (hS : Sg ⊆ Sg₁)
    (havΓ : ∀ x t, Γ₁ x = some t → Γ x = none → t.loc.Avoids e)
    (havS : ∀ l ∈ Sg₁, l ∉ Sg → l.Avoids e) :
    ∃ D' : HasType DD FD Θ ⟨Γ₁, Sg₁, C, A, N, U, A', N', U', e, t⟩,
      DNode.ShapeK id (DNode.e _ _ D) (DNode.e _ _ D') ∧ KeepsKeys D D' := by
  obtain ⟨D', c⟩ := lem_weaken_gs D hΓ hS havΓ havS
  have h : DNode.ShapeK id (DNode.e _ _ D) (DNode.e _ _ D') :=
    c.shapeK fun r J => by cases r <;> simp [Judg.keyOf, wkJ]
  exact ⟨D', h, h.keepsKeys⟩

end SoCal
