/-
`⊢fun fd` at a clause-complete body derivation (`FunOk.BodyCC`), and the fact
that a derivation whose subject binds a region carries a T-LetRegion node
(`HasType.regionNode`).

A function body may bind regions: T-LetRegion masks the key it adds, so a
`⊢fun` derivation may type a body that opens local regions
(`SoCal.Examples.Legal.L21.funOk`, a `⊢fun` derivation of a body
`letregion R3 : U in …`). lem:body-local-regions gives the regions the
judgments of a body derivation add.
-/
import SoCal.Results.RegionBinders

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- `⊢fun fd` at a clause-complete body derivation. -/
def FunOk.BodyCC {fd : FunDecl} : FunOk DD FD Θ fd → Prop
  | .tFun _ _ _ _ _ _ D _ _ _ => D.ClauseComplete

theorem DNode.HasRegionNode.of_child {n c : DNode DD FD} {i : ℕ} (hc : n.children[i]? = some c)
    (h : c.HasRegionNode) : n.HasRegionNode := by
  obtain ⟨a, m, hm, hr⟩ := h
  exact ⟨i :: a, m, by simp [DNode.subAt, hc, hm], hr⟩

/-- A derivation whose subject binds a region carries a T-LetRegion node. -/
theorem HasType.regionNode {J : Judg} (D : HasType DD FD Θ J) :
    J.e.regionBinders ≠ [] → (DNode.e _ J D).HasRegionNode := by
  refine HasType.rec
    (motive_1 := fun Θ J D => J.e.regionBinders ≠ [] → (DNode.e _ J D).HasRegionNode)
    (motive_2 := fun Θ J D => J.pat.regionBinders ≠ [] → (DNode.p _ J D).HasRegionNode)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar => intros; simp_all [Expr.regionBinders]
  case tLoc => intros; simp_all [Expr.regionBinders]
  case tData => intros; simp_all [Expr.regionBinders]
  case tApp => intros; simp_all [Expr.regionBinders]
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ h
    simp only [Expr.regionBinders, ne_eq, List.append_eq_nil_iff, not_and_or] at h
    rcases h with h | h
    · exact DNode.HasRegionNode.of_child (i := 0) rfl (ih₁ h)
    · exact DNode.HasRegionNode.of_child (i := 1) rfl (ih₂ h)
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp h
    simp only [Expr.regionBinders] at h
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨p, hp, hxp⟩ := Pat.mem_listRegionBinders.1 hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    refine DNode.HasRegionNode.of_child (i := i + 1) ?_ (ihp ⟨i, hi⟩ (List.ne_nil_of_mem hxp))
    simp [DNode.children, List.getElem?_ofFn, hi]
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih h
    exact DNode.HasRegionNode.of_child (i := 0) rfl (ih (by simpa [Expr.regionBinders] using h))
  case tAdvTags =>
    intros; rename_i D ih h
    exact DNode.HasRegionNode.of_child (i := 0) rfl (ih (by simpa [Expr.regionBinders] using h))
  case tAdvField =>
    intros; rename_i D ih h
    exact DNode.HasRegionNode.of_child (i := 0) rfl (ih (by simpa [Expr.regionBinders] using h))
  case tAfter =>
    intros; rename_i D ih h
    exact DNode.HasRegionNode.of_child (i := 0) rfl (ih (by simpa [Expr.regionBinders] using h))
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih h
    exact ⟨[], _, rfl, rfl⟩
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih h
    exact DNode.HasRegionNode.of_child (i := 0) rfl (ih (by simpa [Pat.regionBinders] using h))

end SoCal
