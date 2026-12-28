/-
lem:preservation-ap's transformation chain, step by step, on the actual
declaration-body derivation and the actual D-App contraction.

Step 1 (Freshen) is `funBody_subst_fresh_discharge`. Step 2, here, applies
lem:subst-loc to the result-region component `σ_out` (the one root `L^R` at the
call's output location) at the freshened body's derivation, discharging each of
its hypotheses from the configuration's binder discipline, the supply's
freshness, the T-App premises and region adequacy.
-/
import SoCal.Results.ChainNames
import SoCal.Results.SubstFreshDischarge
import SoCal.Results.BodyNoStart
import SoCal.Results.BodyCensus

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

theorem Ctx.locs_fill (E : Ctx) (r : Expr) : ∀ l ∈ r.locs, l ∈ (E.fill r).locs := by
  induction E with
  | hole => exact fun l h => h
  | letC x t E e₂ ih =>
    intro l h
    simp only [Ctx.fill, Expr.locs, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inl (ih l h))

mutual
theorem Expr.bareRegions_nil : ∀ (e : Expr), e.regionBinders = [] → e.starts = [] → e.bareRegions = []
  | .val _, _, _ => rfl
  | .app _ _ _, _, _ => rfl
  | .datacon _ _ _, _, _ => rfl
  | .letE _ _ e₁ e₂, h₁, h₂ => by
    simp only [Expr.regionBinders, Expr.starts, List.append_eq_nil_iff] at h₁ h₂
    simp [Expr.bareRegions, Expr.bareRegions_nil e₁ h₁.1 h₂.1, Expr.bareRegions_nil e₂ h₁.2 h₂.2]
  | .letloc _ le e, h₁, h₂ => by
    simp only [Expr.regionBinders, Expr.starts, List.append_eq_nil_iff] at h₁ h₂
    simp only [Expr.bareRegions, Expr.bareRegions_nil e h₁ h₂.2, List.append_nil]
    cases le <;> simp_all [LocExpr.starts, LocExpr.bareRegions]
  | .letregion _ _ _, h₁, _ => by simp [Expr.regionBinders] at h₁
  | .case _ ps, h₁, h₂ => by
    simp only [Expr.regionBinders, Expr.starts] at h₁ h₂
    exact Pat.bareRegions_nil ps h₁ h₂
theorem Pat.bareRegions_nil : ∀ (ps : List Pat), Pat.listRegionBinders ps = [] → Pat.listStarts ps = [] →
    Pat.listBareRegions ps = []
  | [], _, _ => rfl
  | .mk _ _ e :: ps, h₁, h₂ => by
    simp only [Pat.listRegionBinders, Pat.regionBinders, Pat.listStarts, Pat.starts,
      List.append_eq_nil_iff] at h₁ h₂
    simp [Pat.listBareRegions, Pat.bareRegions, Expr.bareRegions_nil e h₁.1 h₂.1,
      Pat.bareRegions_nil ps h₁.2 h₂.2]
end

/-- The body judgment of `⊢fun fd` with outputs `∅` and `{L^R}`, at subject `e`. -/
noncomputable def bodyJudg (DD : Decls) (Θ : Theta) (fd : FunDecl) (e : Expr) : Judg :=
  ⟨paramEnv fd.params fd.scheme.args,
    {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2},
    fun _ => none,
    bootA DD Θ fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom,
    rootFamily DD Θ fd.scheme.res.loc.atom fd.scheme.res.loc.pos.region, ∅,
    bootA DD Θ fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom, ∅,
    {fd.scheme.res.loc}, e, fd.scheme.res⟩

/-- The body judgment's environments name only scheme-quantified atoms and
regions. -/
theorem bodyJudg_named {fd : FunDecl} (hshape : fd.scheme.Shaped fd.params.length) (e : Expr)
    (BA : Set Atom) :
    NamedIn {a | a ∈ fd.scheme.quant.map Prod.fst} BA {R | R ∈ fd.scheme.quant.map Prod.snd}
      (bodyJudg DD Θ fd e).Γ (bodyJudg DD Θ fd e).Sg (bodyJudg DD Θ fd e).C (bodyJudg DD Θ fd e).A
      (bodyJudg DD Θ fd e).N (bodyJudg DD Θ fd e).U := by
  have hparam := paramEnv_loc hshape
  obtain ⟨hql, -, -, hres⟩ := hshape
  have hresq : fd.scheme.res.loc = Loc.root (fd.scheme.quant[fd.params.length]'(by omega)).1
      (fd.scheme.quant[fd.params.length]'(by omega)).2 := hres (by omega)
  have hqmem : (fd.scheme.quant[fd.params.length]'(by omega)) ∈ fd.scheme.quant := List.getElem_mem _
  have hroot : ∀ l ∈ {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2},
      l.atom ∈ fd.scheme.quant.map Prod.fst ∧ l.pos.region ∈ fd.scheme.quant.map Prod.snd := by
    rintro l ⟨q, hq, rfl⟩
    exact ⟨List.mem_map_of_mem (List.mem_of_mem_take hq), List.mem_map_of_mem (List.mem_of_mem_take hq)⟩
  have hra : fd.scheme.res.loc.atom ∈ fd.scheme.quant.map Prod.fst := by
    rw [hresq]; exact List.mem_map_of_mem hqmem
  have hrr : fd.scheme.res.loc.pos.region ∈ fd.scheme.quant.map Prod.snd := by
    rw [hresq]; exact List.mem_map_of_mem hqmem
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
  refine ⟨fun a ha => Or.inl ?_, fun R hR => ?_⟩
  · rcases EnvAtoms.elim ha with h | h | h | h | h | h
    · obtain ⟨x, t, hx, rfl⟩ := h; exact (hroot _ (hparam x t hx)).1
    · obtain ⟨l, hl, rfl⟩ := h; exact (hroot l hl).1
    · obtain ⟨k, le, hk, -⟩ := h; simp [bodyJudg] at hk
    · rw [hboot a h]; exact hra
    · obtain ⟨l, ⟨hl, -⟩, rfl⟩ := h; rw [hl]; exact hra
    · obtain ⟨l, hl, -⟩ := h; simp [bodyJudg] at hl
  · rcases hR with ((((((h | h) | h) | h) | h) | h) | h)
    · obtain ⟨x, t, hx, rfl⟩ := h; exact (hroot _ (hparam x t hx)).2
    · obtain ⟨l, hl, rfl⟩ := h; exact (hroot l hl).2
    · obtain ⟨k, le, hk, -⟩ := h; simp [bodyJudg] at hk
    · have : R = fd.scheme.res.loc.pos.region := by
        by_contra hne; simp [bodyJudg, AEnv.regionsOcc, bootA, hne] at h
      rw [this]; exact hrr
    · obtain ⟨l, ⟨-, hl, -⟩, rfl⟩ := h; rw [hl]; exact hrr
    · obtain ⟨l, hl, -⟩ := h; simp [bodyJudg] at hl
    · simp at h

/-- The result-region component of the call location substitution: the one root
`L^R` (the scheme's result location) at the call's output location. -/
def sigmaOut (fd : FunDecl) (lout : Loc) : LocSubst :=
  LocSubst.one fd.scheme.res.loc.atom lout.atom fd.scheme.res.loc.pos.region lout.pos.region lout.pos.path

/-- Step 2: lem:subst-loc at `σ_out`, applied to the freshened body's
derivation at T-FunctionDef's judgment. Every hypothesis of lem:subst-loc is
discharged: the target region and atom occur in the call term, hence in the
configuration's main expression, where declaration scope puts no
scheme-quantified name and the supply puts no pick; the freshened body names
only scheme-quantified names and picks, and scheme regions and its own
region binders, which are supply regions (`HasType.namedB`,
`freshen_bare_supply`); the After root case is lem:function-result-root-pending read
at the freshened derivation (`HasType.afterRoot_of_out`); type agreement is
T-App's result-type premise with the scheme's root agreement. The result has the
freshened derivation's keyed shape under `σ_out`'s position map, is
clause-complete, and its trace keys and `MustAgree` are the images.

Nothing is asked of the body's region binders or `start`s: a body may bind
regions and start them. -/
theorem ap_stage_out {whole : Expr} {Lm : Atom} {Rm : Region} (hsb : SinglyBound whole FD Lm Rm)
    {fd : FunDecl} (hfd : fd ∈ FD) (hshape : fd.scheme.Shaped fd.params.length)
    {S : Store} {M : MEnv} {s rest : Supply} {e₀ : Expr}
    (hs : s.FreshFor FD Θ S M whole) (hfr : freshenE Ren.id s fd.body = some (e₀, rest))
    (D' : HasType DD FD Θ (bodyJudg DD Θ fd e₀)) (hcc : D'.ClauseComplete)
    {lout : Loc} (hlw : lout ∈ whole.locs) {τro : Ty} (hR : Θ lout.pos.region = some τro)
    (hτ : TypeAt DD τro lout.pos.path fd.scheme.res.ty)
    (hθ : Θ fd.scheme.res.loc.pos.region = some fd.scheme.res.ty) :
    ∃ D'' : HasType DD FD Θ
      ⟨(sigmaOut fd lout).tenv (bodyJudg DD Θ fd e₀).Γ, (sigmaOut fd lout).locSet (bodyJudg DD Θ fd e₀).Sg,
        (sigmaOut fd lout).cenv (bodyJudg DD Θ fd e₀).C, (sigmaOut fd lout).aenv (bodyJudg DD Θ fd e₀).A,
        (sigmaOut fd lout).locSet (bodyJudg DD Θ fd e₀).N, (sigmaOut fd lout).locSet (bodyJudg DD Θ fd e₀).U,
        (sigmaOut fd lout).aenv (bodyJudg DD Θ fd e₀).A', (sigmaOut fd lout).locSet (bodyJudg DD Θ fd e₀).N',
        (sigmaOut fd lout).locSet (bodyJudg DD Θ fd e₀).U', (sigmaOut fd lout).expr e₀,
        (sigmaOut fd lout).lty (bodyJudg DD Θ fd e₀).t⟩,
      DNode.ShapeK (sigmaOut fd lout).pos (DNode.e _ _ D') (DNode.e _ _ D'') ∧ D''.ClauseComplete ∧
      tracesW D''.traces = (sigmaOut fd lout).pos '' tracesW D'.traces ∧
      tracesWall D''.traces = (sigmaOut fd lout).pos '' tracesWall D'.traces ∧
      tracesFirstRead D''.traces = (sigmaOut fd lout).pos '' tracesFirstRead D'.traces ∧
      D''.mustAgree = (sigmaOut fd lout).pos '' D'.mustAgree := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hfd
  obtain ⟨-, -, -, -, hdecl⟩ := hsb
  obtain ⟨hdA, hdR, -, -⟩ := hdecl i hi
  have hqA : ∀ a ∈ FD[i].scheme.quant.map Prod.fst, a ∉ whole.atoms := fun a ha =>
    (hdA a (List.mem_append_left _ ha)).1
  have hqR : ∀ R ∈ FD[i].scheme.quant.map Prod.snd, R ∉ whole.regions := fun R hR =>
    (hdR R (List.mem_append_left _ (List.mem_dedup.2 hR))).1
  have hsA : ∀ a ∈ s.atoms, a ∉ whole.atoms := fun a ha => (hs.2.2.2.1 a ha).2.1
  have hL'w : lout.atom ∈ whole.atoms := List.mem_map_of_mem hlw
  have hR'w : lout.pos.region ∈ whole.regions :=
    List.mem_append_left _ (List.mem_map_of_mem (f := fun l : Loc => l.pos.region) hlw)
  have hbind := freshenE_atomBinders _ _ _ _ _ hfr
  have hB : ∀ a ∈ e₀.atomBinders.map Prod.fst, a ∈ {a | a ∈ s.atoms} := fun a ha => by
    show a ∈ s.atoms; rw [hbind]; exact List.mem_append_left _ ha
  -- the freshened body's bare regions are its binders, all supply regions (`freshen_bare_supply`)
  obtain ⟨hbb, hbs⟩ := freshen_bare_supply D' hcc
    (fun R => bootA_ne_unstarted (DD := DD) (Θ := Θ) _ _ R) hfr
  have hsR : ∀ R ∈ s.regions, R ∉ whole.regions := fun R h => (hs.2.2.2.2.1 R h).2.2.1
  have hsF : ∀ R ∈ s.regions, R ∉ funsRegions FD := fun R h => (hs.2.2.2.2.1 R h).2.2.2.1
  have hnamed := bodyJudg_named (DD := DD) (Θ := Θ) hshape e₀ {a | a ∈ s.atoms}
  have hcen := D'.namedB hcc (fun r h => Or.inr (hbs r (hbb r h))) hB
    (hnamed.mono_R (NR' := {R | R ∈ FD[i].scheme.quant.map Prod.snd} ∪ {R | R ∈ s.regions})
      Set.subset_union_left)
  have hnotw : ∀ a, (a ∈ {a | a ∈ FD[i].scheme.quant.map Prod.fst} ∨ a ∈ {a | a ∈ s.atoms}) →
      a ∉ whole.atoms := by
    rintro a (h | h)
    · exact hqA a h
    · exact hsA a h
  have hRne : ∀ R ∈ InputRegions (bodyJudg DD Θ FD[i] e₀).Γ (bodyJudg DD Θ FD[i] e₀).Sg
      (bodyJudg DD Θ FD[i] e₀).C (bodyJudg DD Θ FD[i] e₀).A (bodyJudg DD Θ FD[i] e₀).N
      (bodyJudg DD Θ FD[i] e₀).U [], R ≠ lout.pos.region := fun R hR he =>
    hqR R (hnamed.2 hR) (he ▸ hR'w)
  have hresF : FD[i].scheme.res.loc.atom ∈ funsAtoms FD := by
    simp only [funsAtoms, List.mem_flatMap]
    exact ⟨FD[i], List.getElem_mem hi, by
      simp only [FunDecl.atoms, locAtoms, List.map_append, List.mem_append]
      exact Or.inl (List.mem_map_of_mem (by simp [Scheme.locs]))⟩
  have hresR : FD[i].scheme.res.loc.pos.region ∈ funsRegions FD := by
    simp only [funsRegions, List.mem_flatMap]
    exact ⟨FD[i], List.getElem_mem hi, by
      simp only [FunDecl.regions, locRegions, List.map_append, List.mem_append]
      exact Or.inl (Or.inl (List.mem_map_of_mem (by simp [Scheme.locs])))⟩
  refine lem_subst_loc_keys D' hcc ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ (Or.inr ⟨?_, ?_⟩) ⟨?_, ?_⟩ ?_ ?_
    ⟨_, _, hθ, hR, hτ⟩ ⟨constFam DD Θ FD[i].scheme.res.loc.pos.region FD[i].scheme.res.loc.atom,
      by simp [bodyJudg, bootA]⟩
  · intro h
    simp only [Expr.regions, locRegions, List.mem_append, List.mem_map] at h
    rcases h with ⟨l, hl, hle⟩ | h
    · rcases (hcen l (Or.inl hl)).2 with h' | h'
      · exact hqR _ (hle ▸ h') hR'w
      · exact hsR _ (hle ▸ h') hR'w
    · exact hsR _ (hbs _ (hbb _ h)) hR'w
  · exact fun h => hRne _ (InputRegions.inΓ h) rfl
  · exact fun h => hRne _ (InputRegions.inSg h) rfl
  · exact fun h => hRne _ (InputRegions.inC h) rfl
  · exact fun h => hRne _ (InputRegions.inA h) rfl
  · exact fun h => hRne _ (InputRegions.inN h) rfl
  · exact fun h => hRne _ (InputRegions.inU h) rfl
  · intro h
    obtain ⟨l, hl, hle⟩ := List.mem_map.1 h
    exact hnotw _ (hle ▸ (hcen l (Or.inl hl)).1) hL'w
  · have hf : ∀ a ∈ EnvAtoms (bodyJudg DD Θ FD[i] e₀).Γ (bodyJudg DD Θ FD[i] e₀).Sg
        (bodyJudg DD Θ FD[i] e₀).C (bodyJudg DD Θ FD[i] e₀).A (bodyJudg DD Θ FD[i] e₀).N
        (bodyJudg DD Θ FD[i] e₀).U, a ≠ lout.atom := fun a ha he =>
      hnotw a (hnamed.1 a ha) (he ▸ hL'w)
    exact ⟨fun h => hf _ (EnvAtoms.intro (Or.inl h)) rfl,
      fun h => hf _ (EnvAtoms.intro (Or.inr (Or.inl h))) rfl,
      fun h => hf _ (EnvAtoms.intro (Or.inr (Or.inr (Or.inl h)))) rfl,
      fun h => hf _ (EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inl h))))) rfl,
      fun h => hf _ (EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))) rfl,
      fun h => hf _ (EnvAtoms.intro (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))) rfl⟩
  · rintro a rfl h
    exact hsA _ (hB _ h) hL'w
  · rintro R rfl h
    exact hsR _ (hbs _ h) hR'w
  · exact fun h => hsF _ (hbs _ (hbb _ h)) hresR
  · refine D'.afterRoot_of_out hcc (L := FD[i].scheme.res.loc.atom) (fun h => ?_)
      (fun h => hsF _ (hbs _ h) hresR)
      (fun l hl => by simp [bodyJudg] at hl) (fun l hl _ => by
        simp only [bodyJudg, Set.mem_singleton_iff] at hl; rw [hl])
    exact (hs.2.2.2.1 _ (hB _ h)).2.2 hresF

end SoCal
