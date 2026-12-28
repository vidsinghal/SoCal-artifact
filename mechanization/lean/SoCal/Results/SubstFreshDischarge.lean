/-
The caller discharge of lem:subst-fresh at lem:preservation-ap: at the declaration D-App
unfolds, the body's T-FunctionDef derivation meets every hypothesis of the
lem:subst-fresh, for the supply D-App chose (and for every supply fit
for the transition), from the assumptions lem:preservation-ap already makes:
`⊢fun` of the declaration at a clause-complete body derivation, and the
configuration's global binder uniqueness and scope discipline (`SinglyBound`).

The body's output pending-location set is shown empty on the original
derivation (`funBody_pending_empty`, Results/PendingOut), before any renaming;
nothing here reads lem:subst-fresh's conclusion, clause-complete-stable's
Freshen case, or application preservation.
-/
import SoCal.Results.SubstFreshRegion
import SoCal.Results.PendingOut

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- A parameter's location is a quantified root (T-FunctionDef's `Σ_b`). -/
theorem paramEnv_loc {fd : FunDecl} (hshape : fd.scheme.Shaped fd.params.length) :
    ∀ x t, paramEnv fd.params fd.scheme.args x = some t →
      t.loc ∈ {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2} := by
  obtain ⟨hql, hal, hargs, -⟩ := hshape
  intro x t h
  simp only [paramEnv, Option.map_eq_some_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  have hm := List.mem_of_find?_eq_some hp
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem hm
  have hj' : j < fd.params.length := by simp at hj; omega
  have hpe : p.2 = fd.scheme.args[j]'(by omega) := by rw [← e]; simp
  refine ⟨fd.scheme.quant[j]'(by omega), ?_, hpe ▸ hargs j hj' (by omega) (by omega)⟩
  exact List.mem_iff_getElem.2 ⟨j, by simp; omega, by simp⟩

/-- T-FunctionDef's six body components name only the declaration's scheme
locations, so they satisfy environment-name containment for any
configuration whose declarations include `fd`. -/
theorem funBody_grounded {fd : FunDecl} (hfd : fd ∈ FD) (hshape : fd.scheme.Shaped fd.params.length)
    (M : MEnv) (whole : Expr) :
    Grounded FD (paramEnv fd.params fd.scheme.args)
      {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2} (fun _ => none)
      (bootA DD Θ fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom)
      (rootFamily DD Θ fd.scheme.res.loc.atom fd.scheme.res.loc.pos.region) ∅ M whole := by
  have hsch : ∀ l ∈ fd.scheme.locs, l.atom ∈ funsAtoms FD ∧ l.pos.region ∈ funsRegions FD := by
    intro l hl
    have ha : l.atom ∈ fd.atoms := by
      simp only [FunDecl.atoms, locAtoms, List.map_append, List.mem_append]
      exact Or.inl (List.mem_map_of_mem hl)
    have hr : l.pos.region ∈ fd.regions := by
      simp only [FunDecl.regions, locRegions, List.map_append, List.mem_append]
      exact Or.inl (Or.inl (List.mem_map_of_mem hl))
    exact ⟨List.mem_flatMap.2 ⟨fd, hfd, ha⟩, List.mem_flatMap.2 ⟨fd, hfd, hr⟩⟩
  have hroot : ∀ l ∈ {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2},
      l ∈ fd.scheme.locs := by
    rintro l ⟨q, hq, rfl⟩
    simp only [Scheme.locs, List.mem_append]
    exact Or.inl (Or.inl (List.mem_map_of_mem (List.mem_of_mem_take hq)))
  have hres : fd.scheme.res.loc ∈ fd.scheme.locs := by simp [Scheme.locs]
  have hboot : ∀ a ∈ (bootA DD Θ fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom).atoms,
      a = fd.scheme.res.loc.atom := by
    rintro a ⟨R', F, π, h, hF⟩
    simp only [bootA] at h
    split_ifs at h
    simp only [Option.some.injEq, AState.started.injEq] at h
    subst h
    simp only [constFam] at hF
    split_ifs at hF
    simp only [Option.some.injEq] at hF
    exact hF.symm
  refine ⟨?_, ?_⟩
  · rintro a ((((((h | h) | h) | h) | h) | h)) <;> refine Or.inr ?_
    · obtain ⟨x, t, hx, rfl⟩ := h
      exact (hsch _ (hroot _ (paramEnv_loc hshape x t hx))).1
    · obtain ⟨l, hl, rfl⟩ := h
      exact (hsch _ (hroot _ hl)).1
    · obtain ⟨k, le, hk, -⟩ := h; simp at hk
    · rw [hboot a h]; exact (hsch _ hres).1
    · obtain ⟨l, ⟨hl, -⟩, rfl⟩ := h
      rw [hl]; exact (hsch _ hres).1
    · obtain ⟨l, hl, -⟩ := h; simp at hl
  · rintro R ((((((h | h) | h) | h) | h) | h)) <;> refine Or.inr ?_
    · obtain ⟨x, t, hx, rfl⟩ := h
      exact (hsch _ (hroot _ (paramEnv_loc hshape x t hx))).2
    · obtain ⟨l, hl, rfl⟩ := h
      exact (hsch _ (hroot _ hl)).2
    · obtain ⟨k, le, hk, -⟩ := h; simp at hk
    · have : R = fd.scheme.res.loc.pos.region := by
        by_contra hne; simp [AEnv.regionsOcc, bootA, hne] at h
      rw [this]; exact (hsch _ hres).2
    · obtain ⟨l, ⟨-, hl, -⟩, rfl⟩ := h
      rw [hl]; exact (hsch _ hres).2
    · obtain ⟨l, hl, -⟩ := h; simp at hl

/-- At a `⊢fun` body, the body's region binders are pairwise distinct and none
is a scheme region (`SinglyBound`'s uniqueness). -/
theorem body_regions_nodup_not_quant {whole : Expr} {L : Atom} {R : Region} (hsb : SinglyBound whole FD L R)
    {i : ℕ} (hi : i < FD.length) :
    FD[i].body.boundRegions.Nodup ∧ ∀ r ∈ FD[i].body.boundRegions, r ∉ FD[i].scheme.quant.map Prod.snd := by
  obtain ⟨-, hnd, -⟩ := hsb
  have hnd' := (List.nodup_append.1 (List.nodup_append.1 hnd).1).2.1
  have hsub : FD[i].boundRegions.Sublist (FD.flatMap FunDecl.boundRegions) :=
    sublist_flatMap_of_mem' (List.getElem_mem hi)
  have h := hnd'.sublist hsub
  simp only [FunDecl.boundRegions] at h
  exact ⟨(List.nodup_append.1 h).2.1, fun r hr hq =>
    (List.nodup_append.1 h).2.2 r (List.mem_dedup.2 hq) r hr rfl⟩

/-- T-FunctionDef's six body components name only scheme regions. -/
theorem funBody_inputRegions {fd : FunDecl} (hshape : fd.scheme.Shaped fd.params.length) :
    InputRegions (paramEnv fd.params fd.scheme.args)
      {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2} (fun _ => none)
      (bootA DD Θ fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom)
      (rootFamily DD Θ fd.scheme.res.loc.atom fd.scheme.res.loc.pos.region) ∅ [] ⊆
      {R | R ∈ fd.scheme.quant.map Prod.snd} := by
  have hparam := paramEnv_loc hshape
  obtain ⟨hql, -, -, hres⟩ := hshape
  have hresq : fd.scheme.res.loc = Loc.root (fd.scheme.quant[fd.params.length]'(by omega)).1
      (fd.scheme.quant[fd.params.length]'(by omega)).2 := hres (by omega)
  have hrr : fd.scheme.res.loc.pos.region ∈ fd.scheme.quant.map Prod.snd := by
    rw [hresq]; exact List.mem_map_of_mem (List.getElem_mem _)
  have hroot : ∀ l ∈ {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2},
      l.pos.region ∈ fd.scheme.quant.map Prod.snd := by
    rintro l ⟨q, hq, rfl⟩
    exact List.mem_map_of_mem (List.mem_of_mem_take hq)
  intro R hR
  rcases hR with ((((((h | h) | h) | h) | h) | h) | h)
  · obtain ⟨x, t, hx, rfl⟩ := h; exact hroot _ (hparam x t hx)
  · obtain ⟨l, hl, rfl⟩ := h; exact hroot l hl
  · obtain ⟨k, le, hk, -⟩ := h; simp at hk
  · have : R = fd.scheme.res.loc.pos.region := by
      by_contra hne; simp [AEnv.regionsOcc, bootA, hne] at h
    rw [this]; exact hrr
  · obtain ⟨l, ⟨-, hl, -⟩, rfl⟩ := h; rw [hl]; exact hrr
  · obtain ⟨l, hl, -⟩ := h; simp at hl
  · simp at h

/-- The caller discharge of lem:subst-fresh. At a D-App step, with `Function(f)` returning `fd`
(`FunctionLookup`), `⊢fun fd` holding at a clause-complete body derivation (the
declaration hypothesis of lem:preservation-ap), the configuration satisfying
`SinglyBound`, and `s` the supply D-App chose (any supply fit for the
transition): the body's T-FunctionDef derivation has `N_b' = ∅` and
`U_b' = {L^R}`, and `Freshen(e₀)` with that supply has a derivation at the
identical six components and the same outputs `A_b; ∅; {L^R}` and type, of the
original's keyed shape with the same rule at every node (keys moved only at the
regions the body binds, which Freshen renames), clause-complete, and with the
same trace keys.

The keyed shape is
`∃ g, (∀ q, q.region ∉ e.boundRegions → g q = q) ∧ DNode.ShapeKE g`, as in
lem:subst-fresh: the body may bind regions, and Freshen renames them. -/
theorem funBody_subst_fresh_discharge {whole : Expr} {Lm : Atom} {Rm : Region}
    (hsb : SinglyBound whole FD Lm Rm) {f : Var} {ts : Scheme} {xs : List Var} {e : Expr}
    (hfun : FunctionLookup FD f ts xs e)
    (hok : ∀ fd ∈ FD, fd.name = f → ∃ h : FunOk DD FD Θ fd, h.BodyCC)
    {S : Store} {M : MEnv} {s rest : Supply} {e₀ : Expr}
    (hs : s.FreshFor FD Θ S M whole) (hfr : freshenE Ren.id s e = some (e₀, rest)) :
    ∃ fd ∈ FD, fd.name = f ∧ fd.scheme = ts ∧ fd.params = xs ∧ fd.body = e ∧
      ∃ (D : HasType DD FD Θ ⟨paramEnv fd.params fd.scheme.args,
          {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2},
          fun _ => none,
          bootA DD Θ fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom,
          rootFamily DD Θ fd.scheme.res.loc.atom fd.scheme.res.loc.pos.region, ∅,
          bootA DD Θ fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom, ∅,
          {fd.scheme.res.loc}, e, fd.scheme.res⟩)
        (D' : HasType DD FD Θ ⟨paramEnv fd.params fd.scheme.args,
          {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2},
          fun _ => none,
          bootA DD Θ fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom,
          rootFamily DD Θ fd.scheme.res.loc.atom fd.scheme.res.loc.pos.region, ∅,
          bootA DD Θ fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom, ∅,
          {fd.scheme.res.loc}, e₀, fd.scheme.res⟩),
        D.ClauseComplete ∧ D'.ClauseComplete ∧
        (∃ g : Pos → Pos, (∀ q : Pos, q.region ∉ e.boundRegions → g q = q) ∧
          DNode.ShapeKE g (DNode.e _ _ D) (DNode.e _ _ D')) ∧ KeepsKeys D D' := by
  obtain ⟨fd, hfd, hname, hts, hxs, hbody, -⟩ := hfun
  obtain ⟨hok, hcc⟩ := hok fd hfd hname
  refine ⟨fd, hfd, hname, hts, hxs, hbody, ?_⟩
  subst hbody
  obtain ⟨i, hi, hfdi⟩ := List.getElem_of_mem hfd
  obtain ⟨hrnd, hnq⟩ := body_regions_nodup_not_quant hsb hi
  rw [hfdi] at hrnd hnq
  cases hok with
  | tFun N' U' hshape hatoms hvars D hdisch hU hR =>
    have hscope : ScopeA fd.body := hfdi ▸ scopeA_of_singlyBound hsb hi
    have hN' : N' = ∅ := funBody_pending_empty (hdisch := hdisch) (hU := hU) hcc hscope.1
    subst hN' hU
    obtain ⟨hbin, hΓ, -⟩ := funBody_subst_fresh_hyps (DD := DD) (Θ := Θ) hsb hi (hfdi ▸ hshape)
    rw [hfdi] at hbin hΓ
    have hrr : fd.scheme.res.loc.pos.region ∈ fd.scheme.quant.map Prod.snd := by
      obtain ⟨hql, -, -, hres⟩ := hshape
      rw [hres (by omega)]; exact List.mem_map_of_mem (List.getElem_mem _)
    have hbinR : ∀ R ∈ fd.body.boundRegions,
        R ∉ InputRegions (paramEnv fd.params fd.scheme.args)
          {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2} (fun _ => none)
          (bootA DD Θ fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom)
          (rootFamily DD Θ fd.scheme.res.loc.atom fd.scheme.res.loc.pos.region) ∅ [] ∧
        R ∉ (bootA DD Θ fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom).regionsOcc ∧
        R ∉ LocSet.regions (∅ : LocSet) ∧ R ∉ LocSet.regions ({fd.scheme.res.loc} : LocSet) ∧
        R ≠ fd.scheme.res.loc.pos.region := by
      intro R hR
      have hRq := hnq R hR
      have hRr : R ≠ fd.scheme.res.loc.pos.region := fun h => hRq (h ▸ hrr)
      refine ⟨fun h => hRq (funBody_inputRegions (DD := DD) (Θ := Θ) hshape h), fun h => ?_,
        by simp [LocSet.regions], by simpa [LocSet.regions] using hRr, hRr⟩
      exact hRq (funBody_inputRegions (DD := DD) (Θ := Θ) hshape (InputRegions.inA h))
    obtain ⟨D', sh, hk⟩ := lem_subst_fresh_keeps D hcc ⟨fd, hfd, rfl⟩
      (funBody_grounded hfd hshape M whole) hs hfr hscope hrnd
      (fun a ha => ⟨(hbin a ha).1, (hbin a ha).2.1, by simp [LocSet.atoms], (hbin a ha).2.2.1,
        (hbin a ha).2.2.2⟩) hbinR hΓ
    exact ⟨D, D', hcc, hk.cc hcc, sh, hk⟩

/-- D-App's own supply: a D-App contraction carries the declaration it
unfolds and the supply it freshens the body with, fit for the transition. -/
theorem BStep.app_inv {whole : Expr} {Θ₁ Θ₂ : Theta} {S S₂ : Store} {M M₂ : MEnv} {f : Var}
    {locs : List Loc} {vs : List Val} {r : Expr}
    (B : BStep DD FD whole Θ₁ S M (.app f locs vs) Θ₂ S₂ M₂ r) :
    ∃ ts xs e e₀ s rest, FunctionLookup FD f ts xs e ∧ s.FreshFor FD Θ₁ S M whole ∧
      freshenE Ren.id s e = some (e₀, rest) ∧ Θ₂ = Θ₁ ∧ S₂ = S ∧ M₂ = M ∧
      r = (LocSubst.expr ⟨ts.quant, locs⟩ e₀).substVec xs vs := by
  cases B with
  | app _ _ _ ts xs e e₀ s rest hfun _ _ _ _ hs hfr =>
    exact ⟨ts, xs, e, e₀, s, rest, hfun, hs, hfr, rfl, rfl, rfl, rfl⟩

/-- The discharge of lem:subst-fresh read at an actual D-App contraction `B`: the supply
instantiated is the one `B` carries, and the freshened body is the one its
reduct substitutes into.

The keyed shape is as in `funBody_subst_fresh_discharge`, under a map `g`
fixing every position off the body's region binders. -/
theorem BStep.app_subst_fresh {whole : Expr} {Lm : Atom} {Rm : Region}
    (hsb : SinglyBound whole FD Lm Rm) {Θ₁ Θ₂ : Theta} {S S₂ : Store} {M M₂ : MEnv} {f : Var}
    {locs : List Loc} {vs : List Val} {r : Expr}
    (B : BStep DD FD whole Θ₁ S M (.app f locs vs) Θ₂ S₂ M₂ r)
    (hok : ∀ fd ∈ FD, fd.name = f → ∃ h : FunOk DD FD Θ₁ fd, h.BodyCC) :
    ∃ ts xs e₀, r = (LocSubst.expr ⟨ts.quant, locs⟩ e₀).substVec xs vs ∧
    ∃ fd ∈ FD, fd.scheme = ts ∧ fd.params = xs ∧
      ∃ (D : HasType DD FD Θ₁ ⟨paramEnv fd.params fd.scheme.args,
          {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2},
          fun _ => none,
          bootA DD Θ₁ fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom,
          rootFamily DD Θ₁ fd.scheme.res.loc.atom fd.scheme.res.loc.pos.region, ∅,
          bootA DD Θ₁ fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom, ∅,
          {fd.scheme.res.loc}, fd.body, fd.scheme.res⟩)
        (D' : HasType DD FD Θ₁ ⟨paramEnv fd.params fd.scheme.args,
          {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2},
          fun _ => none,
          bootA DD Θ₁ fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom,
          rootFamily DD Θ₁ fd.scheme.res.loc.atom fd.scheme.res.loc.pos.region, ∅,
          bootA DD Θ₁ fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom, ∅,
          {fd.scheme.res.loc}, e₀, fd.scheme.res⟩),
        D.ClauseComplete ∧ D'.ClauseComplete ∧
        (∃ g : Pos → Pos, (∀ q : Pos, q.region ∉ fd.body.boundRegions → g q = q) ∧
          DNode.ShapeKE g (DNode.e _ _ D) (DNode.e _ _ D')) ∧ KeepsKeys D D' := by
  obtain ⟨ts, xs, e, e₀, s, rest, hfun, hs, hfr, -, -, -, hr⟩ := B.app_inv
  obtain ⟨fd, hfd, -, hts, hxs, hbody, D, D', h⟩ := funBody_subst_fresh_discharge hsb hfun hok hs hfr
  subst hbody
  exact ⟨ts, xs, e₀, hr, fd, hfd, hts, hxs, D, D', h⟩

end SoCal
