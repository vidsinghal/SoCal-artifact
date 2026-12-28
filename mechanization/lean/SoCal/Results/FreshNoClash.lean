/-
The contractum of a clash contraction is not a capture: after `freshenE` with
a supply fresh for the transition, no binder of the freshened subject `e₀`
bears a name of a substituted value, so the substitution applied to `e₀` is
the plain replacement and no substituted name stands under a binder of that
name.

Every binder of `e₀` is a supply name (`freshenE_bvars`,
`freshenE_atomBinders`, `freshenE_rb`). The names of D-Let-Val's value occur in
the redex, hence in the complete term, which the supply avoids. D-Case's field
locations stand on the rule's own fresh atoms, which the supply avoids
(`hsL`), at the scrutinee's region, which occurs in the redex.
-/
import SoCal.Results.ApRoute
import SoCal.Results.ChainNames
import SoCal.Results.RegionBinders
import SoCal.Skeleton.StepWhole

namespace SoCal

variable {DD : Decls} {FD : List FunDecl}

/-- Freshening with a supply fresh for the transition leaves no binder that
bears a name of values whose names occur in the complete term or, for atoms,
are outside the supply. -/
theorem freshen_noClash {Θ : Theta} {S : Store} {M : MEnv} {whole e e₀ : Expr} {s rest : Supply}
    (hs : s.FreshFor FD Θ S M whole) (hfr : freshenE Ren.id s e = some (e₀, rest)) {vs : List Val}
    (hv : ∀ v ∈ vs, ∀ x ∈ v.vars, x ∈ whole.allVars)
    (ha : ∀ v ∈ vs, ∀ l ∈ v.locs, l.atom ∉ s.atoms)
    (hr : ∀ v ∈ vs, ∀ l ∈ v.locs, l.pos.region ∈ whole.regions) : ¬ Clash vs e₀ := by
  rintro (⟨v, hv', x, hx, hb⟩ | ⟨v, hv', l, hl, hb⟩ | ⟨v, hv', l, hl, hb⟩)
  · exact (hs.2.2.2.2.2 x (freshenE_bvars e _ _ _ _ hfr x hb)).1 (hv v hv' x hx)
  · refine ha v hv' l hl ?_
    rw [freshenE_atomBinders e _ _ _ _ hfr]
    exact List.mem_append_left _ hb
  · exact (hs.2.2.2.2.1 _ ((freshenE_rb e Ren.id s hfr).1 _ hb)).2.2.1 (hr v hv' l hl)

/-- The contractum of a clash contraction is a plain replacement into a
subject with no clash: `r' = e₀[v⃗/x⃗]` where no binder of `e₀` bears a name of
a `v_i`. The redex's names occur in the complete term (as they do under
D-Ctx). -/
theorem FStep.reduct_noClash {whole : Expr} {Θ : Theta} {S : Store} {M : MEnv} {r : Expr}
    {Θ' : Theta} {S' : Store} {M' : MEnv} {r' : Expr} (B : FStep DD FD whole Θ S M r Θ' S' M' r')
    (hsub : Expr.NamesSub r whole) :
    ∃ (e₀ : Expr) (xs : List Var) (vs : List Val), r' = e₀.substVec xs vs ∧ ¬ Clash vs e₀ := by
  cases B with
  | letVal x t v₁ e₂ e₀ s rest hcd hclash hs hfr =>
    refine ⟨e₀, [x], [v₁], rfl, freshen_noClash hs hfr (fun v hv y hy => ?_) (fun v hv l hl hm => ?_)
      (fun v hv l hl => ?_)⟩ <;> (simp only [List.mem_singleton] at hv; subst hv)
    · exact hsub.vars y (by simp [Expr.allVars, hy])
    · exact (hs.2.2.2.1 _ hm).2.1 (hsub.atoms _ (by
        simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append, List.mem_cons,
          List.mem_append, List.mem_map]
        exact Or.inr (Or.inl ⟨l, hl, rfl⟩)))
    · exact hsub.regions _ (by
        simp only [Expr.regions, Expr.locs, locRegions, List.map_cons, List.map_append, List.mem_cons,
          List.mem_append, List.mem_map]
        exact Or.inl (Or.inr (Or.inl ⟨l, hl, rfl⟩)))
  | case ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs e₀ s rest hc hread hK hpat huniq hn hbty hm hp
      hd₀ hcj fac hd hf₀ self hLfs hLnd hfresh hpos hxnd hand hcd hclash hs hsL hfr =>
    refine ⟨e₀, _, _, rfl, freshen_noClash hs hfr (fun v hv y hy => ?_) (fun v hv l hl hm => ?_)
      (fun v hv l hl => ?_)⟩ <;> obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hv
    · simp [Val.vars] at hy
    · simp only [Val.locs, List.mem_singleton] at hl; subst hl
      refine hsL _ hm ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by have := List.mem_range.1 hk; omega)]
      exact List.getElem_mem _
    · simp only [Val.locs, List.mem_singleton] at hl; subst hl
      have hreg : (casePos ls.pos K m k).region = ls.pos.region := by unfold casePos; split_ifs <;> rfl
      rw [hreg]
      exact hsub.regions _ (by simp [Expr.regions, Expr.locs, Val.locs, locRegions])

end SoCal
