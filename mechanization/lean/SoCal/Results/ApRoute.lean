/-
The text's route for lem:preservation-ap's argument substitution
(rename the parameters to fresh variables, then substitute one argument at a
time) is D-App's simultaneous substitution at a general variable environment. The
identity's side conditions are discharged at the carried body: its bound
variables are Freshen's picks, fresh for the complete term and so for every
argument; the renamed parameters are chosen outside `dom Γ`, where every
variable argument lies (its value premise types it there).
-/
import SoCal.Results.ApSingly
import SoCal.Results.SubstPlain

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

theorem Supply.Rest.mem_vars {a b : Supply} (h : a.Rest b) {w : Var} (hw : w ∈ a.vars) : w ∈ b.vars := by
  obtain ⟨k, hk⟩ := h.2.2; rw [hk] at hw; exact List.mem_of_mem_drop hw

/-- Freshen binds only variables it takes from the supply. -/
theorem freshenE_bvars : ∀ (e : Expr) (ρ : Ren) (s s' : Supply) (e' : Expr),
    freshenE ρ s e = some (e', s') → ∀ w ∈ e'.bvars, w ∈ s.vars := by
  intro e
  induction e using Expr.rec (motive_2 := fun p => ∀ (ρ : Ren) (s s' : Supply) (e' : Expr),
      freshenE ρ s p.body = some (e', s') → ∀ w ∈ e'.bvars, w ∈ s.vars)
    (motive_3 := fun ps => ∀ (ρ : Ren) (s s' : Supply) (ps' : List Pat),
      freshenPats ρ s ps = some (ps', s') → ∀ w ∈ Pat.listBvars ps', w ∈ s.vars) with
  | val v => intro ρ s s' e' h; obtain ⟨rfl, rfl⟩ := freshenE_val h; simp [Expr.bvars]
  | app f ls vs => intro ρ s s' e' h; obtain ⟨rfl, rfl⟩ := freshenE_app h; simp [Expr.bvars]
  | datacon K l vs => intro ρ s s' e' h; obtain ⟨rfl, rfl⟩ := freshenE_datacon h; simp [Expr.bvars]
  | letE x t e₁ e₂ ih₁ ih₂ =>
    intro ρ s s' e' h
    obtain ⟨x', s₁, e₁', s₂, e₂', h₁, h₂, h₃, rfl⟩ := freshenE_letE h
    obtain ⟨hv, -, -⟩ := Supply.takeVar_eq h₁
    have r₂ := (freshenE_rest _ _ _ _ _ h₂)
    intro w hw
    simp only [Expr.bvars, List.mem_cons, List.mem_append] at hw
    rw [hv]
    rcases hw with rfl | hw | hw
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih₁ _ _ _ _ h₂ w hw)
    · exact List.mem_cons_of_mem _ (r₂.mem_vars (ih₂ _ _ _ _ h₃ w hw))
  | letloc l le e ih =>
    intro ρ s s' e' h
    obtain ⟨a', s₁, e₁', h₁, h₂, rfl⟩ := freshenE_letloc h
    obtain ⟨-, -, hv⟩ := Supply.takeAtom_eq h₁
    intro w hw
    rw [← hv]; exact ih _ _ _ _ h₂ w hw
  | letregion R τ e ih =>
    intro ρ s s' e' h
    obtain ⟨R', s₁, e₁', h₁, h₂, rfl⟩ := freshenE_letregion h
    obtain ⟨-, -, hv⟩ := Supply.takeRegion_eq h₁
    intro w hw
    rw [← hv]; exact ih _ _ _ _ h₂ w hw
  | case v ps ih =>
    intro ρ s s' e' h
    obtain ⟨ps', h₁, rfl⟩ := freshenE_case h
    exact ih _ _ _ _ h₁
  | mk K bs e ih => rename_i ρ s s' e' h w hw; exact ih ρ s s' e' h w hw
  | nil =>
    rename_i ρ s s' ps' h w hw
    simp only [freshenPats, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp [Pat.listBvars] at hw
  | cons p ps ihp ihps =>
    rename_i ρ s s' ps' h w hw
    obtain ⟨K, bs, e⟩ := p
    obtain ⟨names, s₁, e', s₂, ps₁, h₁, h₂, h₃, rfl⟩ := freshenPats_cons h
    obtain ⟨hl, hv, -, -⟩ := Supply.takeBinders_eq h₁
    have r₂ := freshenE_rest _ _ _ _ _ h₂
    simp only [Pat.listBvars, Pat.bvars, List.mem_append] at hw
    rw [hv]
    rcases hw with (hw | hw) | hw
    · rw [clauseBinders_fst hl] at hw; exact List.mem_append_left _ hw
    · exact List.mem_append_right _ (ihp _ _ _ _ h₂ w hw)
    · exact List.mem_append_right _ (r₂.mem_vars (ihps _ _ _ _ h₃ w hw))

mutual
/-- Relocation moves no variable binder. -/
theorem Expr.bvars_mapLocs (f : Loc → Loc) (g : Region → Region) :
    ∀ e : Expr, (e.mapLocs f g).bvars = e.bvars
  | .val _ => rfl
  | .app _ _ _ => rfl
  | .datacon _ _ _ => rfl
  | .letE x t e₁ e₂ => by
    simp only [Expr.mapLocs, Expr.bvars, Expr.bvars_mapLocs f g e₁, Expr.bvars_mapLocs f g e₂]
  | .letloc _ _ e => by simp only [Expr.mapLocs, Expr.bvars]; exact Expr.bvars_mapLocs f g e
  | .letregion _ _ e => by simp only [Expr.mapLocs, Expr.bvars]; exact Expr.bvars_mapLocs f g e
  | .case _ ps => by simp only [Expr.mapLocs, Expr.bvars]; exact Pat.bvars_listMapLocs f g ps
theorem Pat.bvars_listMapLocs (f : Loc → Loc) (g : Region → Region) :
    ∀ ps : List Pat, Pat.listBvars (Pat.listMapLocs f g ps) = Pat.listBvars ps
  | [] => rfl
  | .mk K bs e :: ps => by
    simp only [Pat.listMapLocs, Pat.mapLocs, Pat.listBvars, Pat.bvars, List.map_map,
      Expr.bvars_mapLocs f g e, Pat.bvars_listMapLocs f g ps]
    rfl
end

/-- At D-App, at any variable environment `Γ`, the text's route equals D-App's
simultaneous substitution: rename the parameters `x⃗` of the carried body
`σ(Freshen(body))` to distinct variables `z⃗`, fresh for that body and for
`x⃗` and outside `dom Γ`, then substitute the arguments one at a time. The
body binds only Freshen's picks, fresh for the redex and so for every argument
variable; every argument variable is in `dom Γ` (its value premise). -/
theorem ap_rename_route {f : Var} {locs : List Loc} {vs : List Val} {S : Store} {M : MEnv}
    {s rest : Supply} {body e₀ : Expr} {ts : Scheme} (xs : List Var)
    (hs : s.FreshFor FD Θ S M (.app f locs vs)) (hfr : freshenE Ren.id s body = some (e₀, rest))
    {Γ : TEnv} (hΓv : ∀ v ∈ vs, ∀ w ∈ v.vars, (Γ w).isSome)
    (zs : List Var) (h₁ : xs.length = zs.length) (h₂ : zs.length = vs.length) (hnd : zs.Nodup)
    (hze : ∀ z ∈ zs, z ∉ (LocSubst.expr ⟨ts.quant, locs⟩ e₀).allVars) (hzx : ∀ z ∈ zs, z ∉ xs)
    (hzΓ : ∀ z ∈ zs, Γ z = none) :
    ((LocSubst.expr ⟨ts.quant, locs⟩ e₀).renameAll xs zs).substAll zs vs =
      (LocSubst.expr ⟨ts.quant, locs⟩ e₀).substVec xs vs := by
  refine Expr.rename_then_subst _ xs zs vs h₁ h₂ hnd hze hzx (fun v hv w hw hb => ?_)
    (fun v hv z hz hzv => by have := hΓv v hv z hzv; rw [hzΓ z hz] at this; cases this)
  have hb' : w ∈ e₀.bvars := by
    have : (LocSubst.expr ⟨ts.quant, locs⟩ e₀).bvars = e₀.bvars := Expr.bvars_mapLocs _ _ e₀
    rw [this] at hb; exact hb
  have hpick := (hs.2.2.2.2.2 w (freshenE_bvars _ _ _ _ _ hfr w hb')).1
  exact hpick (by simp only [Expr.allVars, List.mem_cons, List.mem_flatMap]; exact Or.inr ⟨v, hv, hw⟩)

end SoCal
