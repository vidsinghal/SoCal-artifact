/-
lem:preservation-le, item rp:singly: the reassembled reduct
`let x = e₁'' in e₂` satisfies global binder uniqueness and scope discipline.
The inner package gives it of `e₁''`. The contraction freshened `e₁''`'s new
binders away from `e₂`'s, and every name `e₁''` gains is one the contraction
freshens or one a declaration binds, and neither occurs in the whole term
(the declaration names by def:singlybound's declaration scope, a typed body
naming only names its declaration binds: the name census).
-/
import SoCal.Results.OpenSyntax
import SoCal.Results.LEScope
import SoCal.Results.NameCensus
import SoCal.Results.ApSingly
import SoCal.Results.ChainNames
import SoCal.Results.PreservationCA
import SoCal.Results.CallSubst
import SoCal.Results.BodyNoStart
import SoCal.Results.WorldAdequacy
import SoCal.Results.FreshenRegions

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### A typed body names only what its declaration binds -/

theorem funOk_quant_atoms {fd : FunDecl} {i : ℕ} (hi : i < fd.scheme.quant.length) :
    fd.scheme.quant[i].1 ∈ fd.boundAtoms :=
  List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem hi))

theorem funOk_quant_regions {fd : FunDecl} {i : ℕ} (hi : i < fd.scheme.quant.length) :
    fd.scheme.quant[i].2 ∈ fd.boundRegions :=
  List.mem_append_left _ (List.mem_dedup.2 (List.mem_map_of_mem (List.getElem_mem hi)))

theorem funOk_body_atoms {fd : FunDecl} (h : FunOk DD FD Θ fd) (hcc : h.BodyCC) :
    ∀ x ∈ fd.body.atoms, x ∈ fd.boundAtoms := by
  cases h with
  | tFun N' U' hshape hatoms hvars D hdisch hU hR =>
    intro x hx
    have hres : fd.scheme.res.loc.atom ∈ fd.boundAtoms := by
      have hn : fd.params.length < fd.scheme.quant.length := by rw [hshape.1]; omega
      rw [hshape.2.2.2 hn]; exact funOk_quant_atoms hn
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    rcases atom_census_rec.1 _ D hcc l hl with h | ⟨l', ⟨q, hq, rfl⟩, he⟩ | ⟨l', hl', he⟩ | ⟨l', hl', -⟩ |
        ⟨R, F, π, hR, hF⟩
    · exact List.mem_append_right _ h
    · rw [← he]
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_take hq)
      exact funOk_quant_atoms hk
    · rw [← he, hl'.1]; exact hres
    · exact absurd hl' (Set.notMem_empty _)
    · simp only [bootA] at hR
      split_ifs at hR
      simp only [Option.some.injEq, AState.started.injEq] at hR
      subst hR
      simp only [constFam] at hF
      split_ifs at hF
      rw [← Option.some.inj hF]; exact hres

theorem funOk_body_regions {fd : FunDecl} (h : FunOk DD FD Θ fd) (hcc : h.BodyCC) :
    ∀ R ∈ fd.body.regions, R ∈ fd.boundRegions := by
  cases h with
  | tFun N' U' hshape hatoms hvars D hdisch hU hR =>
    intro R hR
    have hres : fd.scheme.res.loc.pos.region ∈ fd.boundRegions := by
      have hn : fd.params.length < fd.scheme.quant.length := by rw [hshape.1]; omega
      rw [hshape.2.2.2 hn]; exact funOk_quant_regions hn
    have hboot : ∀ R', (bootA DD Θ fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom).Started R' →
        R' ∈ fd.boundRegions := by
      rintro R' ⟨F, hF⟩
      simp only [bootA] at hF
      split_ifs at hF with he
      rw [he]; exact hres
    rcases region_census_rec.1 _ D hcc R hR with h | ⟨l', ⟨q, hq, rfl⟩, he⟩ | ⟨l', hl', he⟩ | ⟨l', hl', -⟩ |
        h | h
    · exact List.mem_append_right _ h
    · rw [← he]
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_take hq)
      exact funOk_quant_regions hk
    · rw [← he, hl'.2.1]; exact hres
    · exact absurd hl' (Set.notMem_empty _)
    · exact hboot R h
    · exact hboot R h

/-! ### The names a contraction's reduct gains -/

theorem Expr.atoms_mapLocs (f : Loc → Loc) (g : Region → Region) (e : Expr) {a : Atom}
    (h : a ∈ (e.mapLocs f g).atoms) : ∃ l ∈ e.locs, (f l).atom = a := by
  simp only [Expr.atoms, locAtoms, Expr.locs_mapLocs', List.map_map, List.mem_map, Function.comp] at h
  exact h

theorem Expr.atoms_substV (e : Expr) (s : Var → Option Val) {a : Atom} (h : a ∈ (e.substV s).atoms) :
    a ∈ e.atoms ∨ ∃ l ∈ ValLocs s, l.atom = a := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h
  rcases Expr.locs_substV_sub e s l hl with h | h
  · exact Or.inl (List.mem_map_of_mem h)
  · exact Or.inr ⟨l, h, rfl⟩

/-- Every atom of a contraction's reduct is one of its redex's, one it
freshens, or one a declaration binds. -/
theorem BStep.atoms_reduct (hok : FunsOkCC DD FD Θ) {whole : Expr} {S : Store} {M : MEnv} {r : Expr}
    {Θ' : Theta} {S' : Store} {M' : MEnv} {r' : Expr} (B : BStep DD FD whole Θ S M r Θ' S' M' r') :
    ∀ a ∈ r'.atoms, a ∈ r.atoms ∨ a ∈ B.freshAtoms ∨ a ∈ FD.flatMap FunDecl.boundAtoms := by
  intro a ha
  cases B with
  | letVal x t v₁ e₂ =>
    left
    rcases Expr.atoms_substV _ _ ha with h | ⟨l, hl, rfl⟩
    · exact Expr.atoms_letE_right h
    · obtain ⟨v, hv, hlv⟩ := ValLocs.vecSubst_sub hl
      simp only [List.mem_singleton] at hv; subst hv
      simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append, List.mem_cons,
        List.mem_append]
      exact Or.inr (Or.inl (List.mem_map_of_mem hlv))
  | letRegion R τ e Rf hf hred =>
    subst hred
    left
    exact (show a ∈ e.atoms from Expr.atoms_openRegion ha)
  | letLocStart L R τ e Lf c hτ hc hf hred | letLocTags L L' ρ K e Lf c hc hf hred
  | letLocField L L' L₀ ρ K j τ' e Lf c cK g hc hcK Dv hf hred
  | letLocAfter L L' ρ τ' e Lf c c' hc Dv hf hred =>
    subst hred
    rcases Expr.atoms_openAtoms ha with h | h
    · left
      simp only [Expr.atoms, locAtoms] at h
      simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append, List.mem_cons,
        List.mem_append]
      exact Or.inr (Or.inr h)
    · right; left; simpa [BStep.freshAtoms] using h
  | dataCon K l vs i CF hc =>
    left
    simp only [Expr.atoms, Expr.locs, Val.locs, locAtoms, List.map_cons, List.map_nil,
      List.mem_singleton] at ha
    subst ha
    simp [Expr.atoms, Expr.locs, locAtoms]
  | case ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs hc hread hK hpat _huniq hn _hbty hm hp hd₀ hcj fac hd hf₀ self
      hLfs hLnd hfr hpos hxnd hand hcd hnc hred =>
    subst hred
    rcases Expr.atoms_substV _ _ ha with h | ⟨l, hl, rfl⟩
    · rcases Expr.atoms_openAtoms h with h | h
      · left
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h
        have hp : Pat.mk K bs eκ ∈ pats := List.mem_of_getElem? hpat
        simp only [Expr.atoms, Expr.locs, locAtoms, List.map_append, List.mem_append, List.mem_map]
        exact Or.inr ⟨l, Pat.locs_sub_listLocs hp (by simp [Pat.locs, hl]), rfl⟩
      · right; left
        obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 h
        exact (List.of_mem_zip hpr).2
    · right; left
      obtain ⟨h, hh, rfl⟩ := caseVals_locs hl
      show Lfs.getD h ⟨0⟩ ∈ Lfs
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact List.getElem_mem _
  | app f locs vs ts xs e e₀ s rest hfun hshape hxs hlocs hcons hs hfr =>
    obtain ⟨fd, hfd, hname, hts, hxs', rfl, -⟩ := hfun
    obtain ⟨hf, hcc⟩ := hok fd hfd
    have hbA := funOk_body_atoms hf hcc
    have hxF : ∀ x ∈ fd.body.atoms, Ren.id.atom x ∉ s.atoms := fun x hx hxs =>
      (hs.2.2.2.1 _ hxs).2.2 (List.mem_flatMap.2 ⟨fd, hfd, by
        simp only [FunDecl.atoms, locAtoms, List.map_append, List.mem_append]
        exact Or.inr hx⟩)
    rcases Expr.atoms_substV _ _ ha with h | ⟨l, hl, rfl⟩
    · obtain ⟨l, hl, rfl⟩ := Expr.atoms_mapLocs _ _ _ h
      rcases LocSubst.loc_atom _ l with e₁ | e₁ <;> rw [e₁]
      · -- an atom of `Freshen(e)`: one of `e`'s, or a picked one
        have hfc := freshenE_count _ Ren.id s rest e₀ hfr hs.1 hxF
        rcases hfc.1 _ (List.mem_map_of_mem (f := fun l : Loc => l.atom) hl) with ⟨x, hx, hxe⟩ | hb
        · right; right
          rw [hxe]
          exact List.mem_flatMap.2 ⟨fd, hfd, hbA x hx⟩
        · right; left
          simp only [BStep.freshAtoms]
          rw [freshenE_atomBinders _ Ren.id s rest e₀ hfr]
          exact List.mem_append_left _ hb
      · rcases LocSubst.atomMap_cases _ l.pos.region l.atom with e₂ | ⟨xp, hxp, -, e₂⟩
        · -- unchanged: as above
          rw [e₂]
          have hfc := freshenE_count _ Ren.id s rest e₀ hfr hs.1 hxF
          rcases hfc.1 _ (List.mem_map_of_mem (f := fun l : Loc => l.atom) hl) with ⟨x, hx, hxe⟩ | hb
          · right; right
            rw [hxe]
            exact List.mem_flatMap.2 ⟨fd, hfd, hbA x hx⟩
          · right; left
            simp only [BStep.freshAtoms]
            rw [freshenE_atomBinders _ Ren.id s rest e₀ hfr]
            exact List.mem_append_left _ hb
        · -- a call location's atom
          left
          rw [e₂]
          have := (List.of_mem_zip hxp).2
          simp only [Expr.atoms, Expr.locs, locAtoms, List.map_append, List.mem_append]
          exact Or.inl (List.mem_map_of_mem this)
    · left
      simp only [Expr.atoms, Expr.locs, locAtoms, List.map_append, List.mem_append]
      exact Or.inr (List.mem_map_of_mem (vecSubst_valLocs hl))

theorem LocSubst.loc_region (σ : LocSubst) (l : Loc) :
    (σ.loc l).pos.region = l.pos.region ∨ ∃ x ∈ σ.pairs, (σ.loc l).pos.region = x.2.pos.region := by
  unfold LocSubst.loc
  cases h : σ.targetPos l.pos.region with
  | none => exact Or.inl rfl
  | some ρ' =>
    right
    simp only [LocSubst.targetPos, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    exact ⟨x, List.mem_of_find?_eq_some hx, rfl⟩

theorem Expr.regions_substV (e : Expr) (s : Var → Option Val) {R : Region} (h : R ∈ (e.substV s).regions) :
    R ∈ e.regions ∨ ∃ l ∈ ValLocs s, l.pos.region = R := by
  simp only [Expr.regions, locRegions, List.mem_append, List.mem_map, Expr.bareRegions_substV] at h ⊢
  rcases h with ⟨l, hl, rfl⟩ | h
  · rcases Expr.locs_substV_sub e s l hl with h | h
    · exact Or.inl (Or.inl ⟨l, h, rfl⟩)
    · exact Or.inr ⟨l, h, rfl⟩
  · exact Or.inl (Or.inr h)

theorem Expr.regions_mapLocs (f : Loc → Loc) (g : Region → Region) (e : Expr) {R : Region}
    (h : R ∈ (e.mapLocs f g).regions) : (∃ l ∈ e.locs, (f l).pos.region = R) ∨ ∃ R₀ ∈ e.bareRegions, g R₀ = R := by
  simp only [Expr.regions, locRegions, List.mem_append, List.mem_map, Expr.locs_mapLocs', Expr.bare_mapLocs'] at h
  rcases h with ⟨l', ⟨l, hl, rfl⟩, rfl⟩ | h
  · exact Or.inl ⟨l, hl, rfl⟩
  · exact Or.inr h

/-- Every region of a contraction's reduct is one of its redex's, one it
freshens, or one a declaration binds. -/
theorem BStep.regions_reduct (hok : FunsOkCC DD FD Θ) {whole : Expr} {S : Store} {M : MEnv} {r : Expr}
    {Θ' : Theta} {S' : Store} {M' : MEnv} {r' : Expr} (B : BStep DD FD whole Θ S M r Θ' S' M' r') :
    ∀ R ∈ r'.regions, R ∈ r.regions ∨ R ∈ B.freshRegions ∨ R ∈ FD.flatMap FunDecl.boundRegions := by
  intro R hR
  cases B with
  | letVal x t v₁ e₂ =>
    left
    rcases Expr.regions_substV _ _ hR with h | ⟨l, hl, rfl⟩
    · exact Expr.regions_letE_right h
    · obtain ⟨v, hv, hlv⟩ := ValLocs.vecSubst_sub hl
      simp only [List.mem_singleton] at hv; subst hv
      exact Expr.regions_letE_left (Expr.regions_mem_loc (by simpa [Expr.locs] using hlv))
  | letRegion R₀ τ e Rf hf hred =>
    subst hred
    rcases Expr.regions_openRegion hR with h | h
    · left
      simp only [Expr.regions, List.mem_append] at h
      simp only [Expr.regions, Expr.locs, Expr.bareRegions, List.mem_append, List.mem_cons]
      exact h.imp id Or.inr
    · right; left; simp [BStep.freshRegions, h]
  | letLocStart L R₀ τ e Lf c hτ hc hf hred | letLocTags L L' ρ K e Lf c hc hf hred
  | letLocField L L' L₀ ρ K j τ' e Lf c cK g hc hcK Dv hf hred
  | letLocAfter L L' ρ τ' e Lf c c' hc Dv hf hred =>
    subst hred
    left
    have h := Expr.regions_openAtoms hR
    simp only [Expr.regions, List.mem_append, locRegions, List.mem_map] at h
    rcases h with ⟨l, hl, rfl⟩ | h
    · exact Expr.regions_mem_loc (by simp [Expr.locs, hl])
    · simp only [Expr.regions, Expr.bareRegions, List.mem_append]
      exact Or.inr (Or.inr h)
  | dataCon K l vs i CF hc =>
    left
    simp only [Expr.regions, Expr.locs, Val.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_nil,
      List.append_nil, List.mem_singleton] at hR
    subst hR
    exact Expr.regions_mem_loc (by simp [Expr.locs])
  | case ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs hc hread hK hpat _huniq hn _hbty hm hp hd₀ hcj fac hd
      hf₀ self hLfs hLnd hfr hpos hxnd hand hcd hnc hred =>
    subst hred
    left
    have hR' : R ∈ eκ.regions ∨ R = ls.pos.region := by
      rcases Expr.regions_substV _ _ hR with h | ⟨l, hl, rfl⟩
      · exact Or.inl (Expr.regions_openAtoms h)
      · obtain ⟨h, -, rfl⟩ := caseVals_locs hl
        exact Or.inr (casePos_region ..)
    rcases hR' with h | h
    · have hp : Pat.mk K bs eκ ∈ pats := List.mem_of_getElem? hpat
      simp only [Expr.regions, List.mem_append, locRegions, List.mem_map] at h ⊢
      rcases h with ⟨l, hl, rfl⟩ | h
      · refine Or.inl ⟨l, ?_, rfl⟩
        simp only [Expr.locs, List.mem_append]
        exact Or.inr (Pat.locs_sub_listLocs hp (by simp [Pat.locs, hl]))
      · refine Or.inr ?_
        simp only [Expr.bareRegions]
        exact Pat.bareRegions_sub_list hp (by simpa [Pat.bareRegions] using h)
    · rw [h]; exact Expr.regions_mem_loc (by simp [Expr.locs, Val.locs])
  | app f locs vs ts xs e e₀ s rest hfun hshape hxs hlocs hcons hs hfr =>
    obtain ⟨fd, hfd, hname, hts, hxs', rfl, -⟩ := hfun
    obtain ⟨hf, hcc⟩ := hok fd hfd
    have hbR := funOk_body_regions hf hcc
    -- a region of `Freshen(e)`: one of the body's (bound by the declaration) or a
    -- supply region (the body may bind regions, region-allocation extension)
    have hfr₀ : ∀ R ∈ e₀.regions, R ∈ s.regions ∨ R ∈ FD.flatMap FunDecl.boundRegions := by
      intro R h
      rcases freshenE_id_regions hfr R h with h | h
      · exact Or.inr (List.mem_flatMap.2 ⟨fd, hfd, hbR _ h⟩)
      · exact Or.inl h
    rcases Expr.regions_substV _ _ hR with h | ⟨l, hl, rfl⟩
    · rcases Expr.regions_mapLocs _ _ _ h with ⟨l, hl, rfl⟩ | ⟨R₁, hR₁, hg⟩
      · rcases LocSubst.loc_region _ l with e₁ | ⟨xp, hxp, e₁⟩ <;> rw [e₁]
        · exact Or.inr (hfr₀ _ (Expr.regions_mem_loc hl))
        · left
          exact Expr.regions_mem_loc (by
            simp only [Expr.locs, List.mem_append]; exact Or.inl (List.of_mem_zip hxp).2)
      · simp only [id] at hg; subst hg
        exact Or.inr (hfr₀ _ (by simp only [Expr.regions, List.mem_append]; exact Or.inr hR₁))
    · left
      exact Expr.regions_mem_loc (by
        simp only [Expr.locs, List.mem_append]; exact Or.inr (vecSubst_valLocs hl))

/-- Every atom a contraction's reduct binds is one its redex binds or one it
freshens. -/
theorem BStep.ab_reduct {whole : Expr} {S : Store} {M : MEnv} {r : Expr}
    {Θ' : Theta} {S' : Store} {M' : MEnv} {r' : Expr} (B : BStep DD FD whole Θ S M r Θ' S' M' r') :
    ∀ a ∈ r'.boundAtoms, a ∈ r.boundAtoms ∨ a ∈ B.freshAtoms := by
  intro a ha
  obtain ⟨ab, hab, rfl⟩ := List.mem_map.1 ha
  cases B with
  | letVal x t v₁ e₂ =>
    left
    obtain ⟨ab₀, hab₀, -, -, he, -⟩ := Expr.ab_substV _ _ ab hab
    rw [he]
    simp only [Expr.boundAtoms, Expr.atomBinders, List.map_append, List.mem_append]
    exact Or.inr (List.mem_map_of_mem hab₀)
  | letRegion R₀ τ e Rf hf hred =>
    subst hred
    left
    rw [Expr.boundAtoms, Expr.abFst_openRegion] at ha
    exact ha
  | letLocStart L R₀ τ e Lf c hτ hc hf hred | letLocTags L L' ρ K e Lf c hc hf hred
  | letLocField L L' L₀ ρ K j τ' e Lf c cK g hc hcK Dv hf hred
  | letLocAfter L L' ρ τ' e Lf c c' hc Dv hf hred =>
    subst hred
    left
    rw [Expr.boundAtoms, Expr.openAtom, Expr.abFst_openAtoms] at ha
    simp only [Expr.boundAtoms, Expr.atomBinders, List.map_cons, List.mem_cons]
    exact Or.inr ha
  | dataCon => simp [Expr.atomBinders] at hab
  | case ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs hc hread hK hpat _huniq hn _hbty hm hp hd₀ hcj fac hd
      hf₀ self hLfs hLnd hfr hpos hxnd hand hcd hnc hred =>
    subst hred
    left
    obtain ⟨ab₁, hab₁, -, -, he₁, -⟩ := Expr.ab_substV _ _ ab hab
    have hm₁ : ab₁.1 ∈ eκ.atomBinders.map Prod.fst := by
      rw [← Expr.abFst_openAtoms eκ ((bs.map (·.2.loc.atom)).zip Lfs)]
      exact List.mem_map_of_mem hab₁
    obtain ⟨ab₀, hab₀, he₀⟩ := List.mem_map.1 hm₁
    rw [he₁, ← he₀]
    have hp : Pat.mk K bs eκ ∈ pats := List.mem_of_getElem? hpat
    simp only [Expr.boundAtoms, Expr.atomBinders]
    exact (Pat.atomBinders_sublist_list hp).subset (by
      simp only [Pat.atomBinders, List.map_append, List.mem_append]
      exact Or.inr (List.mem_map_of_mem hab₀))
  | app f locs vs ts xs e e₀ s rest hfun hshape hxs hlocs hcons hs hfr =>
    right
    obtain ⟨ab₁, hab₁, -, -, he₁, -⟩ := Expr.ab_substV _ _ ab hab
    obtain ⟨ab₀, hab₀, l, -, hla, he, -⟩ := Expr.ab_mapLocs _ _ _ ab₁ hab₁
    rw [he₁, he]
    have hpick : l.atom ∈ s.atoms := by
      rw [freshenE_atomBinders _ Ren.id s rest e₀ hfr, hla]
      exact List.mem_append_left _ (List.mem_map_of_mem hab₀)
    simp only [BStep.freshAtoms]
    rcases LocSubst.loc_atom _ l with e₁ | e₁ <;> rw [e₁]
    · exact hpick
    · rcases LocSubst.atomMap_cases _ l.pos.region l.atom with e₂ | ⟨xp, hxp, hx1, -⟩
      · rw [e₂]; exact hpick
      · exfalso
        obtain ⟨fd, hfd, -, hts, -, -, -⟩ := hfun
        have hq : xp.1 ∈ ts.quant := (List.of_mem_zip hxp).1
        rw [hx1] at hq
        have hq' : l.atom ∈ fd.boundAtoms := by
          rw [FunDecl.boundAtoms, hts]
          exact List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) hq)
        exact (hs.2.2.2.1 _ hpick).2.2 (boundAtoms_funsAtoms hfd hq')

/-! ### Uniqueness and scope at the reassembled `let` -/

theorem List.nodup_append3 {α : Type} {l₁ l₂ l₃ : List α} (h₁ : (l₁ ++ l₃).Nodup) (h₂ : (l₂ ++ l₃).Nodup)
    (hd : ∀ a ∈ l₁, a ∉ l₂) : (l₁ ++ (l₂ ++ l₃)).Nodup := by
  obtain ⟨n₁, -, d₁⟩ := List.nodup_append.1 h₁
  refine List.nodup_append.2 ⟨n₁, h₂, fun a ha b hb he => ?_⟩
  rcases List.mem_append.1 hb with hb | hb
  · exact hd a ha (he ▸ hb)
  · exact d₁ a ha b hb he

theorem count_letE_atoms {x : Var} {t : LTy} {e₁ e₂ : Expr} (a : Atom) :
    (Expr.letE x t e₁ e₂).atoms.count a =
      e₁.atoms.count a + e₂.atoms.count a + (if t.loc.atom = a then 1 else 0) := by
  simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append, List.count_cons,
    List.count_append, beq_iff_eq]
  all_goals (split_ifs <;> omega)

theorem count_letE_regions {x : Var} {t : LTy} {e₁ e₂ : Expr} (R : Region) :
    (Expr.letE x t e₁ e₂).regions.count R =
      e₁.regions.count R + e₂.regions.count R + (if t.loc.pos.region = R then 1 else 0) := by
  simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
    List.count_cons, List.count_append, beq_iff_eq]
  split_ifs <;> omega

/-- lem:preservation-le's item rp:singly: binder uniqueness and scope at the
reassembled `let x = e₁'' in e₂`, from the same at `let x = e₁ in e₂` and at
`e₁''`, where `e₁''`'s binders are `e₁`'s or absent from the old term, and so
are its names. -/
theorem SinglyBound.le_reduct {x : Var} {t : LTy} {e₁ e₁'' e₂ : Expr} {L₀ : Atom} {R₀ : Region}
    (hsb : SinglyBound (.letE x t e₁ e₂) FD L₀ R₀) (hsb₁ : SinglyBound e₁'' FD L₀ R₀)
    (hab : ∀ a ∈ e₁''.boundAtoms, a ∈ e₁.boundAtoms ∨ a ∉ (Expr.letE x t e₁ e₂).atoms)
    (hrb : ∀ R ∈ e₁''.boundRegions, R ∈ e₁.boundRegions ∨ R ∉ (Expr.letE x t e₁ e₂).regions)
    (hat : ∀ a ∈ e₁''.atoms, a ∈ e₁.atoms ∨ a ∉ (Expr.letE x t e₁ e₂).atoms)
    (hrg : ∀ R ∈ e₁''.regions, R ∈ e₁.regions ∨ R ∉ (Expr.letE x t e₁ e₂).regions) :
    SinglyBound (.letE x t e₁'' e₂) FD L₀ R₀ := by
  obtain ⟨hna, hnr, hsa, hsr, hdecl⟩ := hsb
  obtain ⟨hna₁, hnr₁, hsa₁, hsr₁, hdecl₁⟩ := hsb₁
  simp only [Expr.atomBinders, Expr.regionBinders, List.map_append, List.append_assoc] at hna hnr ⊢
  -- `e₂`'s binders against the rest, and against `e₁`'s
  obtain ⟨-, hna₂, hd₁₂⟩ := List.nodup_append.1 hna
  obtain ⟨-, hnr₂, hr₁₂⟩ := List.nodup_append.1 hnr
  have he₂a : ∀ a ∈ e₂.boundAtoms, a ∈ (Expr.letE x t e₁ e₂).atoms := fun a ha =>
    Expr.atoms_letE_right (Expr.boundAtoms_atoms ha)
  have he₂r : ∀ R ∈ e₂.boundRegions, R ∈ (Expr.letE x t e₁ e₂).regions := fun R hR =>
    Expr.regions_letE_right (Expr.boundRegions_regions hR)
  refine ⟨?_, ?_, ?_, ?_, fun i hi => ?_⟩
  · simp only [Expr.atomBinders, List.map_append, List.append_assoc]
    refine List.nodup_append3 (by simpa [List.append_assoc] using hna₁) hna₂ fun a ha hb => ?_
    rcases hab a ha with h | h
    · exact hd₁₂ a h a (List.mem_append_left _ hb) rfl
    · exact h (he₂a a hb)
  · simp only [Expr.regionBinders, List.map_append, List.append_assoc]
    refine List.nodup_append3 (by simpa [List.append_assoc] using hnr₁) hnr₂ fun R hR hb => ?_
    rcases hrb R hR with h | h
    · exact hr₁₂ R h R (List.mem_append_left _ hb) rfl
    · exact h (he₂r R hb)
  · intro ab hab'
    rw [count_letE_atoms]
    rcases List.mem_append.1 hab' with h | h
    · have hc := hsa₁ ab h
      have hmem : ab.1 ∈ e₁''.boundAtoms := List.mem_map_of_mem h
      have ⟨h₂, ht⟩ : ab.1 ∉ e₂.atoms ∧ t.loc.atom ≠ ab.1 := by
        rcases hab _ hmem with h' | h'
        · obtain ⟨⟨a', b'⟩, hb', he⟩ := List.mem_map.1 h'
          simp only at he; subst he
          obtain ⟨h1, h2, -⟩ := singlyBound_let_scope_atom (L₀ := L₀) (R₀ := R₀)
            ⟨by simpa [Expr.atomBinders, List.map_append, List.append_assoc] using hna,
              by simpa [Expr.regionBinders, List.map_append, List.append_assoc] using hnr, hsa, hsr, hdecl⟩
            .hole rfl hb'
          exact ⟨h1, h2⟩
        · exact ⟨fun h'' => h' (Expr.atoms_letE_right h''), fun h'' => h' (h'' ▸ Expr.atoms_letE_ann)⟩
      rw [List.count_eq_zero.2 h₂, if_neg ht]; omega
    · have hc := hsa ab (by simp [Expr.atomBinders, h])
      have hb := Expr.count_atomBinder e₂ ab.1 ab.2 h
      rw [count_letE_atoms] at hc
      have h₁ : e₁.atoms.count ab.1 = 0 := by split_ifs at hc <;> omega
      have ht : ¬ t.loc.atom = ab.1 := fun he => by rw [if_pos he] at hc; omega
      have h₁'' : e₁''.atoms.count ab.1 = 0 := by
        rw [List.count_eq_zero]
        intro hm
        rcases hat _ hm with h' | h'
        · rw [List.count_eq_zero.2 (fun _ => by have := List.count_pos_iff.2 h'; omega)] at h₁
          exact absurd (List.count_pos_iff.2 h') (by omega)
        · exact h' (Expr.atoms_letE_right (List.count_pos_iff.1 (by omega)))
      rw [if_neg ht] at hc ⊢
      omega
  · intro rb hrb'
    rw [count_letE_regions]
    rcases List.mem_append.1 hrb' with h | h
    · have hc := hsr₁ rb h
      have hmem : rb.1 ∈ e₁''.boundRegions := List.mem_map_of_mem h
      have ⟨h₂, ht⟩ : rb.1 ∉ e₂.regions ∧ t.loc.pos.region ≠ rb.1 := by
        rcases hrb _ hmem with h' | h'
        · obtain ⟨⟨R', b'⟩, hb', he⟩ := List.mem_map.1 h'
          simp only at he; subst he
          obtain ⟨h1, h2, -⟩ := singlyBound_let_scope_region (L₀ := L₀) (R₀ := R₀)
            ⟨by simpa [Expr.atomBinders, List.map_append, List.append_assoc] using hna,
              by simpa [Expr.regionBinders, List.map_append, List.append_assoc] using hnr, hsa, hsr, hdecl⟩
            .hole rfl hb'
          exact ⟨h1, h2⟩
        · refine ⟨fun h'' => h' (Expr.regions_letE_right h''), fun h'' => h' ?_⟩
          rw [← h'']
          simp [Expr.regions, Expr.locs, locRegions]
      rw [List.count_eq_zero.2 h₂, if_neg ht]; omega
    · have hc := hsr rb (by simp [Expr.regionBinders, h])
      have hb := Expr.count_binder e₂ rb.1 rb.2 h
      rw [count_letE_regions] at hc
      have h₁ : e₁.regions.count rb.1 = 0 := by split_ifs at hc <;> omega
      have ht : ¬ t.loc.pos.region = rb.1 := fun he => by rw [if_pos he] at hc; omega
      have h₁'' : e₁''.regions.count rb.1 = 0 := by
        rw [List.count_eq_zero]
        intro hm
        rcases hrg _ hm with h' | h'
        · exact absurd (List.count_pos_iff.2 h') (by omega)
        · exact h' (Expr.regions_letE_right (List.count_pos_iff.1 (by omega)))
      rw [if_neg ht] at hc ⊢
      omega
  · obtain ⟨a1, r1, s1, s2⟩ := hdecl i hi
    obtain ⟨a1', r1', -, -⟩ := hdecl₁ i hi
    refine ⟨fun a ha => ⟨fun hm => ?_, (a1 a ha).2⟩, fun R hR => ⟨fun hm => ?_, (r1 R hR).2⟩, s1, s2⟩
    · simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append, List.mem_cons,
        List.mem_append] at hm
      rcases hm with hm | hm | hm
      · exact (a1 a ha).1 (hm ▸ Expr.atoms_letE_ann)
      · exact (a1' a ha).1 hm
      · exact (a1 a ha).1 (Expr.atoms_letE_right (by simpa [Expr.atoms, locAtoms] using hm))
    · have hsplit : R ∈ e₁''.regions ∨ R ∈ e₂.regions ∨ R = t.loc.pos.region := by
        simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
          List.mem_cons, List.mem_append] at hm ⊢
        rcases hm with (h | h | h) | h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl (Or.inl h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inl (Or.inr h))
      rcases hsplit with h | h | h
      · exact (r1' R hR).1 h
      · exact (r1 R hR).1 (Expr.regions_letE_right h)
      · exact (r1 R hR).1 (by rw [h]; simp [Expr.regions, Expr.locs, locRegions])

/-! ### Through the context -/

def Ctx.boundAtoms : Ctx → List Atom
  | .hole => []
  | .letC _ _ E e₂ => E.boundAtoms ++ e₂.boundAtoms

theorem Ctx.boundAtoms_fill (E : Ctx) (r : Expr) {a : Atom} :
    a ∈ (E.fill r).boundAtoms ↔ a ∈ r.boundAtoms ∨ a ∈ E.boundAtoms := by
  induction E with
  | hole => simp [Ctx.fill, Ctx.boundAtoms]
  | letC x t E e₂ ih =>
    simp only [Ctx.fill, Ctx.boundAtoms, Expr.boundAtoms, Expr.atomBinders, List.map_append,
      List.mem_append] at ih ⊢
    rw [ih]; tauto

/-- lem:preservation-le, item rp:singly: the reduct `let x = E'[r'] in e₂`
from the inner package's `E'[r']` and the configuration's
`let x = E'[r] in e₂`. -/
theorem le_singly (hok : FunsOkCC DD FD Θ) {x : Var} {t : LTy} {E' : Ctx} {r r' e₂ : Expr}
    {S : Store} {M : MEnv} {Θ' : Theta} {S' : Store} {M' : MEnv}
    (B : BStep DD FD (.letE x t (E'.fill r) e₂) Θ S M r Θ' S' M' r') {L₀ : Atom} {R₀ : Region}
    (hsb : SinglyBound (.letE x t (E'.fill r) e₂) FD L₀ R₀) (hsb₁ : SinglyBound (E'.fill r') FD L₀ R₀) :
    SinglyBound (.letE x t (E'.fill r') e₂) FD L₀ R₀ := by
  have hfa : ∀ a ∈ B.freshAtoms, a ∉ (Expr.letE x t (E'.fill r) e₂).atoms := fun a ha =>
    (B.freshAtoms_fresh a ha).2.1
  have hfr : ∀ R ∈ B.freshRegions, R ∉ (Expr.letE x t (E'.fill r) e₂).regions := B.fresh_not_whole
  -- a name a declaration binds occurs nowhere in the term
  have hdA : ∀ a ∈ FD.flatMap FunDecl.boundAtoms, a ∉ (Expr.letE x t (E'.fill r) e₂).atoms := by
    intro a ha
    obtain ⟨fd, hfd, ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hfd
    exact ((hsb.2.2.2.2 i hi).1 a ha).1
  have hdR : ∀ R ∈ FD.flatMap FunDecl.boundRegions, R ∉ (Expr.letE x t (E'.fill r) e₂).regions := by
    intro R hR
    obtain ⟨fd, hfd, hR⟩ := List.mem_flatMap.1 hR
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hfd
    exact ((hsb.2.2.2.2 i hi).2.1 R hR).1
  refine SinglyBound.le_reduct hsb hsb₁ (fun a ha => ?_) (fun R hR => ?_) (fun a ha => ?_) (fun R hR => ?_)
  · rcases (Ctx.boundAtoms_fill E' r').1 ha with h | h
    · rcases B.ab_reduct a h with h | h
      · exact Or.inl ((Ctx.boundAtoms_fill E' r).2 (Or.inl h))
      · exact Or.inr (hfa a h)
    · exact Or.inl ((Ctx.boundAtoms_fill E' r).2 (Or.inr h))
  · rcases (Ctx.boundRegions_fill E' r').1 hR with h | h
    · rcases B.rb_reduct R h with h | h
      · exact Or.inl ((Ctx.boundRegions_fill E' r).2 (Or.inl h))
      · exact Or.inr (hfr R h)
    · exact Or.inl ((Ctx.boundRegions_fill E' r).2 (Or.inr h))
  · rcases Ctx.fill_atoms E' r' r ha with h | h
    · exact Or.inl h
    · rcases B.atoms_reduct hok a h with h | h | h
      · exact Or.inl (Ctx.atoms_fill' E' h)
      · exact Or.inr (hfa a h)
      · exact Or.inr (hdA a h)
  · rcases Ctx.fill_regions' E' r' r hR with h | h
    · exact Or.inl h
    · rcases B.regions_reduct hok R h with h | h | h
      · exact Or.inl (Ctx.regions_fill' E' h)
      · exact Or.inr (hfr R h)
      · exact Or.inr (hdR R h)

end SoCal
