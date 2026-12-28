/-
One basic contraction read against a smaller whole term. D-Ctx reads a basic
contraction's freshness against the complete term; lem:preservation-core's let
layer reads "the same basic contraction lifted at the shorter context", whose
complete term is the bound expression. Freshness against the larger term gives
it against the smaller one, and the renaming, fresh names, bound location and
write destination are unchanged.
-/
import SoCal.Package

namespace SoCal

variable {DD : Decls} {FD : List FunDecl}

/-- `e'` names no atom, region or variable that `e` does not. -/
structure Expr.NamesSub (e' e : Expr) : Prop where
  atoms : ∀ a ∈ e'.atoms, a ∈ e.atoms
  regions : ∀ R ∈ e'.regions, R ∈ e.regions
  vars : ∀ x ∈ e'.allVars, x ∈ e.allVars

theorem Expr.NamesSub.letE_left (x : Var) (t : LTy) (e₁ e₂ : Expr) : Expr.NamesSub e₁ (.letE x t e₁ e₂) where
  atoms a h := by
    simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append, List.mem_cons,
      List.mem_append] at h ⊢
    exact Or.inr (Or.inl h)
  regions R h := by
    simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
      List.mem_cons, List.mem_append] at h ⊢
    tauto
  vars y h := by
    simp only [Expr.allVars, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inl h)

theorem FreshAtomDyn.sub {M : MEnv} {e' e : Expr} (h : Expr.NamesSub e' e) {a : Atom}
    (ha : FreshAtomDyn FD M e a) : FreshAtomDyn FD M e' a :=
  ⟨ha.1, fun h' => ha.2.1 (h.atoms a h'), ha.2.2⟩

theorem FreshRegionDyn.sub {Θ : Theta} {S : Store} {M : MEnv} {e' e : Expr} (h : Expr.NamesSub e' e)
    {R : Region} (hR : FreshRegionDyn FD Θ S M e R) : FreshRegionDyn FD Θ S M e' R :=
  ⟨hR.1, hR.2.1, fun h' => hR.2.2.1 (h.regions R h'), hR.2.2.2⟩

theorem Supply.FreshFor.sub {Θ : Theta} {S : Store} {M : MEnv} {e' e : Expr} (h : Expr.NamesSub e' e)
    {s : Supply} (hs : s.FreshFor FD Θ S M e) : s.FreshFor FD Θ S M e' :=
  ⟨hs.1, hs.2.1, hs.2.2.1, fun a ha => (hs.2.2.2.1 a ha).sub h,
    fun R hR => (hs.2.2.2.2.1 R hR).sub h,
    fun x hx => ⟨fun h' => (hs.2.2.2.2.2 x hx).1 (h.vars x h'), (hs.2.2.2.2.2 x hx).2⟩⟩

/-- The same basic contraction, its freshness read against a term `e'` naming
nothing `e` does not. -/
def BStep.reWhole {e e' : Expr} (h : Expr.NamesSub e' e) : {Θ : Theta} → {S : Store} → {M : MEnv} →
    {r : Expr} → {Θ₁ : Theta} → {S₁ : Store} → {M₁ : MEnv} → {r₁ : Expr} →
    BStep DD FD e Θ S M r Θ₁ S₁ M₁ r₁ → BStep DD FD e' Θ S M r Θ₁ S₁ M₁ r₁
  | _, _, _, _, _, _, _, _, .letVal Θ S M x t v₁ e₂ hcd hnc => .letVal Θ S M x t v₁ e₂ hcd hnc
  | _, _, _, _, _, _, _, _, .letRegion Θ S M R τ e₀ Rf hf hr => .letRegion Θ S M R τ e₀ Rf (hf.sub h) hr
  | _, _, _, _, _, _, _, _, .letLocStart Θ S M L R τ e₀ Lf c hτ hc hf hr => .letLocStart Θ S M L R τ e₀ Lf c hτ hc (hf.sub h) hr
  | _, _, _, _, _, _, _, _, .letLocTags Θ S M L L' ρ K e₀ Lf c hc hf hr => .letLocTags Θ S M L L' ρ K e₀ Lf c hc (hf.sub h) hr
  | _, _, _, _, _, _, _, _, .letLocField Θ S M L L' L₀ ρ K j τ' e₀ Lf c cK g hc hcK D hf hr hwo =>
      .letLocField Θ S M L L' L₀ ρ K j τ' e₀ Lf c cK g hc hcK D (hf.sub h) hr hwo
  | _, _, _, _, _, _, _, _, .letLocAfter Θ S M L L' ρ τ' e₀ Lf c c' hc D hf hr hwo =>
      .letLocAfter Θ S M L L' ρ τ' e₀ Lf c c' hc D (hf.sub h) hr hwo
  | _, _, _, _, _, _, _, _, .dataCon Θ S M K l vs i CF hc => .dataCon Θ S M K l vs i CF hc
  | _, _, _, _, _, _, _, _, .case Θ S M ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs hc hread hK hpat _huniq hn _hbty hm hp hd₀ hcj fac hd hf₀
      self hLfs hLnd hf hpos hxnd hand hcd hnc hr hwo =>
      .case Θ S M ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs hc hread hK hpat _huniq hn _hbty hm hp hd₀ hcj fac hd hf₀
        self hLfs hLnd (fun a ha => (hf a ha).sub h) hpos hxnd hand hcd hnc hr hwo
  | _, _, _, _, _, _, _, _, .app Θ S M f locs vs ts xs e₀ e₁ s rest hfun hshape hxs hlocs hcons hs hfr hxnd hqnd hcd =>
      .app Θ S M f locs vs ts xs e₀ e₁ s rest hfun hshape hxs hlocs hcons (hs.sub h) hfr hxnd hqnd hcd

section
variable {e e' : Expr} (h : Expr.NamesSub e' e) {Θ : Theta} {S : Store} {M : MEnv} {r : Expr}
    {Θ₁ : Theta} {S₁ : Store} {M₁ : MEnv} {r₁ : Expr} (B : BStep DD FD e Θ S M r Θ₁ S₁ M₁ r₁)

theorem BStep.reWhole_renaming : (B.reWhole h).renaming = B.renaming := by cases B <;> rfl
theorem BStep.reWhole_freshAtoms : (B.reWhole h).freshAtoms = B.freshAtoms := by cases B <;> rfl
theorem BStep.reWhole_freshRegions : (B.reWhole h).freshRegions = B.freshRegions := by cases B <;> rfl
theorem BStep.reWhole_boundLoc : (B.reWhole h).boundLoc = B.boundLoc := by cases B <;> rfl
theorem BStep.reWhole_writeDest : (B.reWhole h).writeDest = B.writeDest := by cases B <;> rfl
end

end SoCal
