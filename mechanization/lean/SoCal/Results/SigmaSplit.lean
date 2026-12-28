/-
lem:sigma-split (location substitution for a function call): the factorization
`σ = σ_par ∘ σ_out` on the locations, positions, terms,
located types, variable environments and location sets at `σ`'s domain regions;
`σ_par` a relocation; `σ_out` injective on the locations and positions the
freshened body and its six components name.
-/
import SoCal.Results.ApChainSigma

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- The conditions of a relocation (def:locsubst's remark): `f` moves a
location's position by `g` alone; `g` carries residual paths and fixes the
positions of unmoved regions; `f` fixes a location whose atom and region are
both unmoved, keeps unmoved atoms, and sends moved atoms to target atoms. -/
structure IsRelocation (f : Loc → Loc) (g : Pos → Pos) (MA TA : Set Atom) (MR : Set Region) : Prop where
  pos : ∀ l, (f l).pos = g l.pos
  ext : ∀ ρ π, g (ρ.extend π) = (g ρ).extend π
  fix : ∀ l : Loc, l.atom ∉ MA → l.pos.region ∉ MR → f l = l
  fixPos : ∀ ρ : Pos, ρ.region ∉ MR → g ρ = ρ
  atom : ∀ l : Loc, l.atom ∉ MA → (f l).atom = l.atom
  tgt : ∀ l : Loc, l.atom ∈ MA → (f l).atom ∈ TA

namespace SigmaSplit

open Classical

/-- `σ_par` (lem:sigma-split): `σ` at every parameter region (a
domain region other than `R`); at the output region `R'`, `σ`'s own atom map
`a_R` on the atom, the position fixed; the identity elsewhere. -/
noncomputable def parLoc (σ : LocSubst) (R R' : Region) (l : Loc) : Loc :=
  if l.pos.region = R' then ⟨σ.atomMap R l.atom, l.pos⟩
  else if σ.IsDomain l.pos.region ∧ l.pos.region ≠ R then σ.loc l else l

/-- `σ_par`'s position map. -/
noncomputable def parPos (σ : LocSubst) (R : Region) (ρ : Pos) : Pos :=
  if σ.IsDomain ρ.region ∧ ρ.region ≠ R then σ.pos ρ else ρ

theorem parLoc_relocation (σ : LocSubst) (R R' : Region) (hR' : ¬ σ.IsDomain R') :
    IsRelocation (parLoc σ R R') (parPos σ R) {a | a ∈ σ.roots.map Prod.fst}
      ({a | a ∈ σ.roots.map Prod.fst} ∪ {a | ∃ t ∈ σ.targets, t.atom = a})
      {r | σ.IsDomain r ∧ r ≠ R} := by
  have hcase : ∀ r a, a ∈ σ.roots.map Prod.fst → σ.atomMap r a ∈ ({a | a ∈ σ.roots.map Prod.fst} ∪
      {a | ∃ t ∈ σ.targets, t.atom = a}) := by
    intro r a ha
    rcases LocSubst.atomMap_cases σ r a with h | ⟨x, hx, -, h⟩
    · rw [h]; exact Or.inl ha
    · rw [h]; exact Or.inr ⟨x.2, (List.of_mem_zip hx).2, rfl⟩
  refine ⟨fun l => ?_, fun ρ π => ?_, fun l ha hr => ?_, fun ρ hr => ?_, fun l ha => ?_, fun l ha => ?_⟩
  · unfold parLoc parPos
    by_cases h₁ : l.pos.region = R'
    · rw [if_pos h₁, if_neg (fun h => hR' (h₁ ▸ h.1))]
    · rw [if_neg h₁]
      split_ifs <;> first | rfl | exact LocSubst.loc_pos' σ l
  · unfold parPos
    by_cases h : σ.IsDomain ρ.region ∧ ρ.region ≠ R
    · rw [if_pos h, if_pos (show σ.IsDomain (ρ.extend π).region ∧ (ρ.extend π).region ≠ R from h),
        LocSubst.pos_extend]
    · rw [if_neg h, if_neg (show ¬ (σ.IsDomain (ρ.extend π).region ∧ (ρ.extend π).region ≠ R) from h)]
  · unfold parLoc
    by_cases h₁ : l.pos.region = R'
    · rw [if_pos h₁, LocSubst.atomMap_other ha]
    · have hr' : ¬ (σ.IsDomain l.pos.region ∧ l.pos.region ≠ R) := hr
      rw [if_neg h₁, if_neg hr']
  · have hr' : ¬ (σ.IsDomain ρ.region ∧ ρ.region ≠ R) := hr
    unfold parPos; rw [if_neg hr']
  · unfold parLoc
    by_cases h₁ : l.pos.region = R'
    · rw [if_pos h₁]; exact LocSubst.atomMap_other ha
    · rw [if_neg h₁]
      split_ifs
      · rcases LocSubst.loc_atom σ l with h | h
        · exact h
        · rw [h, LocSubst.atomMap_other ha]
      · rfl
  · unfold parLoc
    by_cases h₁ : l.pos.region = R'
    · rw [if_pos h₁]; exact hcase _ _ ha
    · rw [if_neg h₁]
      split_ifs
      · rcases LocSubst.loc_atom σ l with h | h
        · rw [h]; exact Or.inl ha
        · rw [h]; exact hcase _ _ ha
      · exact Or.inl ha

/-- The factorization at one location of a domain region, and at one position. -/
theorem comp_loc (σ : LocSubst) {R R' : Region} {L L' : Atom} {π : Path}
    (hR' : ¬ σ.IsDomain R') (htp : σ.targetPos R = some ⟨R', π⟩) (hL : σ.atomMap R L = L')
    (hL' : L' ∉ σ.roots.map Prod.fst) {l : Loc} (hl : σ.IsDomain l.pos.region) :
    parLoc σ R R' ((LocSubst.one L L' R R' π).loc l) = σ.loc l := by
  rw [LocSubst.one_loc]
  by_cases hr : l.pos.region = R
  · rw [if_pos hr]
    unfold parLoc
    rw [if_pos rfl]
    simp only [LocSubst.loc, hr, htp, Pos.extend]
    congr 1
    by_cases ha : l.atom = L
    · rw [if_pos ha, ha, hL, LocSubst.atomMap_other hL']
    · rw [if_neg ha]
  · rw [if_neg hr]
    unfold parLoc
    rw [if_neg (fun (h : l.pos.region = R') => hR' (h ▸ hl)), if_pos ⟨hl, hr⟩]

theorem comp_pos (σ : LocSubst) {R R' : Region} {L L' : Atom} {π : Path}
    (hR' : ¬ σ.IsDomain R') (htp : σ.targetPos R = some ⟨R', π⟩) {ρ : Pos} (hρ : σ.IsDomain ρ.region) :
    parPos σ R ((LocSubst.one L L' R R' π).pos ρ) = σ.pos ρ := by
  rw [LocSubst.one_pos]
  by_cases hr : ρ.region = R
  · rw [if_pos hr]
    unfold parPos
    rw [if_neg (fun h => hR' h.1)]
    simp only [LocSubst.pos, hr, htp, Pos.extend]
  · rw [if_neg hr]
    unfold parPos
    rw [if_pos ⟨hρ, hr⟩]

end SigmaSplit

open SigmaSplit in
/-- lem:sigma-split, items ss:wf and ss:inj. At a call of
`f` (`FunctionLookup`, `⊢fun` of its declaration at a clause-complete body, the
program's binder discipline, `e₀ = Freshen(body)`), with `σ = ⟨quant, locs⟩`
the call location substitution at the call's own location vector under
T-App's consistency premise, the output target in `N`, the parameter targets
in `Σ`, `Σ ∩ N = ∅`, and the call standing in the program:
* (ss:wf) `σ` and `σ_out` are well formed; `σ_par` is a relocation (moved
  atoms `σ`'s distinguished atoms, moved regions the parameter regions other
  than `R`, target atoms the roots' and targets' atoms); and
  `σ = σ_par ∘ σ_out` on the locations and positions at domain regions of `σ`,
  and on the terms, located types, variable environments and location sets all of
  whose locations stand there;
* the census placing the locations `e₀` and the body's six components name at
  domain regions of `σ` or at regions `e₀` binds (`LocNamed`, `NamedIn` at the
  scheme's atoms, `e₀`'s binders, the scheme's regions and `e₀`'s region
  binders);
* (ss:inj) `σ_out` is injective on those locations and on the positions at the
  scheme's regions.

The census's and ss:inj's region set is
`{r | r ∈ ts.quant.map Prod.snd} ∪ {r | r ∈ e₀.boundRegions}`: a freshened
body may bind regions and locate values there. -/
theorem lem_sigma_split (hwf : WfDecl DD) {whole : Expr} {Lm : Atom} {Rm : Region}
    (hsb : SinglyBound whole FD Lm Rm)
    {f : Var} {ts : Scheme} {xs : List Var} {body : Expr} (hfun : FunctionLookup FD f ts xs body)
    (hok : ∀ fd ∈ FD, fd.name = f → ∃ h : FunOk DD FD Θ fd, h.BodyCC)
    {S : Store} {M : MEnv} {s rest : Supply} {e₀ : Expr}
    (hs : s.FreshFor FD Θ S M whole) (hfr : freshenE Ren.id s body = some (e₀, rest))
    {locs : List Loc} {vs : List Val} {lout : Loc} (hshapeA : ts.Shaped vs.length)
    (hlocs : locs.length = vs.length + 1)
    (hcons : ∀ i κ (hi : i < ts.quant.length) (hκ : κ < ts.quant.length)
      (hi' : i < locs.length) (hκ' : κ < locs.length),
      ts.quant[i].2 = ts.quant[κ].2 → locs[i].pos = locs[κ].pos)
    (hout : locs[vs.length]? = some lout) (hlw : ∀ l ∈ locs, l ∈ whole.locs)
    {Sg N : LocSet} (_hN : lout ∈ N) (_hSg : ∀ l ∈ locs.take vs.length, l ∈ Sg) (_hdisj : Sg ∩ N = ∅) :
    ((⟨ts.quant, locs⟩ : LocSubst).WF ∧
      (LocSubst.one ts.res.loc.atom lout.atom ts.res.loc.pos.region lout.pos.region lout.pos.path).WF ∧
      IsRelocation (parLoc ⟨ts.quant, locs⟩ ts.res.loc.pos.region lout.pos.region)
        (parPos ⟨ts.quant, locs⟩ ts.res.loc.pos.region) {a | a ∈ ts.quant.map Prod.fst}
        ({a | a ∈ ts.quant.map Prod.fst} ∪ {a | ∃ t ∈ locs, t.atom = a})
        {r | (⟨ts.quant, locs⟩ : LocSubst).IsDomain r ∧ r ≠ ts.res.loc.pos.region} ∧
      (∀ l : Loc, (⟨ts.quant, locs⟩ : LocSubst).IsDomain l.pos.region →
        parLoc ⟨ts.quant, locs⟩ ts.res.loc.pos.region lout.pos.region
          ((LocSubst.one ts.res.loc.atom lout.atom ts.res.loc.pos.region lout.pos.region
            lout.pos.path).loc l) = (⟨ts.quant, locs⟩ : LocSubst).loc l) ∧
      (∀ ρ : Pos, (⟨ts.quant, locs⟩ : LocSubst).IsDomain ρ.region →
        parPos ⟨ts.quant, locs⟩ ts.res.loc.pos.region
          ((LocSubst.one ts.res.loc.atom lout.atom ts.res.loc.pos.region lout.pos.region
            lout.pos.path).pos ρ) = (⟨ts.quant, locs⟩ : LocSubst).pos ρ) ∧
      (∀ e : Expr, (∀ l ∈ e.locs, (⟨ts.quant, locs⟩ : LocSubst).IsDomain l.pos.region) →
        ((LocSubst.one ts.res.loc.atom lout.atom ts.res.loc.pos.region lout.pos.region
            lout.pos.path).expr e).mapLocs
          (parLoc ⟨ts.quant, locs⟩ ts.res.loc.pos.region lout.pos.region) id =
          (⟨ts.quant, locs⟩ : LocSubst).expr e) ∧
      (∀ t : LTy, (⟨ts.quant, locs⟩ : LocSubst).IsDomain t.loc.pos.region →
        ((LocSubst.one ts.res.loc.atom lout.atom ts.res.loc.pos.region lout.pos.region
            lout.pos.path).lty t).mapLoc (parLoc ⟨ts.quant, locs⟩ ts.res.loc.pos.region lout.pos.region) =
          (⟨ts.quant, locs⟩ : LocSubst).lty t) ∧
      (∀ Γ : TEnv, (∀ x t, Γ x = some t → (⟨ts.quant, locs⟩ : LocSubst).IsDomain t.loc.pos.region) →
        (fun x => ((LocSubst.one ts.res.loc.atom lout.atom ts.res.loc.pos.region lout.pos.region
            lout.pos.path).tenv Γ x).map
          (LTy.mapLoc (parLoc ⟨ts.quant, locs⟩ ts.res.loc.pos.region lout.pos.region))) =
          (⟨ts.quant, locs⟩ : LocSubst).tenv Γ) ∧
      (∀ X : LocSet, (∀ l ∈ X, (⟨ts.quant, locs⟩ : LocSubst).IsDomain l.pos.region) →
        parLoc ⟨ts.quant, locs⟩ ts.res.loc.pos.region lout.pos.region ''
          (LocSubst.one ts.res.loc.atom lout.atom ts.res.loc.pos.region lout.pos.region
            lout.pos.path).locSet X = (⟨ts.quant, locs⟩ : LocSubst).locSet X)) ∧
    (∃ fd ∈ FD, fd.scheme = ts ∧ ∃ D : HasType DD FD Θ (bodyJudg DD Θ fd e₀), D.ClauseComplete ∧
      (∀ l, (l ∈ e₀.locs ∨ l = fd.scheme.res.loc) →
        LocNamed {a | a ∈ ts.quant.map Prod.fst} {a | a ∈ e₀.atomBinders.map Prod.fst}
          ({r | r ∈ ts.quant.map Prod.snd} ∪ {r | r ∈ e₀.boundRegions}) l) ∧
      NamedIn {a | a ∈ ts.quant.map Prod.fst} {a | a ∈ e₀.atomBinders.map Prod.fst}
        ({r | r ∈ ts.quant.map Prod.snd} ∪ {r | r ∈ e₀.boundRegions}) (bodyJudg DD Θ fd e₀).Γ
        (bodyJudg DD Θ fd e₀).Sg
        (bodyJudg DD Θ fd e₀).C (bodyJudg DD Θ fd e₀).A (bodyJudg DD Θ fd e₀).N
        (bodyJudg DD Θ fd e₀).U) ∧
    (∀ l₁ l₂ : Loc,
      LocNamed {a | a ∈ ts.quant.map Prod.fst} {a | a ∈ e₀.atomBinders.map Prod.fst}
        ({r | r ∈ ts.quant.map Prod.snd} ∪ {r | r ∈ e₀.boundRegions}) l₁ →
      LocNamed {a | a ∈ ts.quant.map Prod.fst} {a | a ∈ e₀.atomBinders.map Prod.fst}
        ({r | r ∈ ts.quant.map Prod.snd} ∪ {r | r ∈ e₀.boundRegions}) l₂ →
      (LocSubst.one ts.res.loc.atom lout.atom ts.res.loc.pos.region lout.pos.region lout.pos.path).loc l₁ =
        (LocSubst.one ts.res.loc.atom lout.atom ts.res.loc.pos.region lout.pos.region lout.pos.path).loc l₂ →
      l₁ = l₂) ∧
    (∀ ρ₁ ρ₂ : Pos, ρ₁.region ∈ ts.quant.map Prod.snd → ρ₂.region ∈ ts.quant.map Prod.snd →
      (LocSubst.one ts.res.loc.atom lout.atom ts.res.loc.pos.region lout.pos.region lout.pos.path).pos ρ₁ =
        (LocSubst.one ts.res.loc.atom lout.atom ts.res.loc.pos.region lout.pos.region lout.pos.path).pos ρ₂ →
      ρ₁ = ρ₂) := by
  obtain ⟨fd, hfd, hname, hts, hxs, hbody, -, D', -, hccD', -, -⟩ :=
    funBody_subst_fresh_discharge hsb hfun hok hs hfr
  subst hts hbody
  obtain ⟨hokf, hccb⟩ := hok fd hfd hname
  obtain ⟨hshape, hatoms⟩ := hokf.facts
  have hlo : lout ∈ locs := List.mem_of_getElem? hout
  -- the freshened body's region binders are supply regions (`freshen_bare_supply`)
  obtain ⟨hbb, hbs⟩ := freshen_bare_supply D' hccD'
    (fun R => bootA_ne_unstarted (DD := DD) (Θ := Θ) _ _ R) hfr
  have hsR : ∀ R ∈ s.regions, R ∉ whole.regions := fun R h => (hs.2.2.2.2.1 R h).2.2.1
  -- the declaration's names are not the program's
  obtain ⟨i, hi, hfdi⟩ := List.getElem_of_mem hfd
  have hdecl := hsb.2.2.2.2 i hi
  rw [hfdi] at hdecl
  obtain ⟨hdA, hdR, -, -⟩ := hdecl
  have hAw : ∀ q ∈ fd.scheme.quant, q.1 ∉ whole.atoms := fun q hq =>
    (hdA q.1 (List.mem_append_left _ (List.mem_map_of_mem hq))).1
  have hRw : ∀ q ∈ fd.scheme.quant, q.2 ∉ whole.regions := fun q hq =>
    (hdR q.2 (List.mem_append_left _ (List.mem_dedup.2 (List.mem_map_of_mem hq)))).1
  have hLw : lout.atom ∈ whole.atoms := List.mem_map_of_mem (hlw lout hlo)
  have hR'w : lout.pos.region ∈ whole.regions :=
    List.mem_append_left _ (List.mem_map_of_mem (f := fun l : Loc => l.pos.region) (hlw lout hlo))
  set σ : LocSubst := ⟨fd.scheme.quant, locs⟩ with hσ
  have hR'nd : ¬ σ.IsDomain lout.pos.region := fun ⟨q, hq, he⟩ => hRw q hq (he ▸ hR'w)
  have hLo : lout.atom ∉ σ.roots.map Prod.fst := fun h => by
    obtain ⟨q, hq, he⟩ := List.mem_map.1 h; exact hAw q hq (he ▸ hLw)
  have hRq : lout.pos.region ∉ fd.scheme.quant.map Prod.snd := fun h => by
    obtain ⟨q, hq, he⟩ := List.mem_map.1 h; exact hRw q hq (he ▸ hR'w)
  -- the result root and its target
  have hn : vs.length < fd.scheme.quant.length := by rw [hshapeA.1]; omega
  have hlen : σ.roots.length = σ.targets.length := by simp [σ, hshapeA.1, hlocs]
  have hres := hshapeA.2.2.2 hn
  have hcons' : ∀ i j (hi : i < σ.roots.length) (hj : j < σ.roots.length),
      σ.roots[i].2 = σ.roots[j].2 → (σ.targets[i]'(hlen ▸ hi)).pos = (σ.targets[j]'(hlen ▸ hj)).pos :=
    fun i j hi hj h => hcons i j hi hj _ _ h
  have hlout : locs[vs.length]'(by omega) = lout := by
    rw [List.getElem?_eq_getElem (by omega)] at hout; exact Option.some.inj hout
  have htp : σ.targetPos fd.scheme.res.loc.pos.region = some ⟨lout.pos.region, lout.pos.path⟩ := by
    have := LocSubst.targetPos_of hlen hcons' (k := vs.length) hn
    rw [hres]; simp only [Loc.root]
    convert this using 2
    simp only [σ]; rw [hlout]
  have hLmap : σ.atomMap fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom = lout.atom := by
    have := LocSubst.atomMap_root hlen hatoms (k := vs.length) hn
    rw [hres]; simp only [Loc.root]
    rw [this]; simp only [σ]; rw [hlout]
  have hwf₁ : σ.WF := by
    refine ⟨hlen, hatoms, fun i j hi hj hi' hj' h => hcons i j hi hj hi' hj' h, fun i j hi hj hi' hj' h => ?_⟩
    have h' : (fd.scheme.quant.map Prod.fst)[i]'(by simpa using hi) =
        (fd.scheme.quant.map Prod.fst)[j]'(by simpa using hj) := by
      simp only [List.getElem_map]; exact h
    have : i = j := (List.Nodup.getElem_inj_iff hatoms).1 h'
    subst this; rfl
  -- the binders of the freshened body are the supply's, fresh for the program
  have hBw : ∀ a ∈ e₀.atomBinders.map Prod.fst, a ∉ whole.atoms := by
    intro a ha
    have hsa := freshenE_atomBinders _ _ _ _ _ hfr
    exact (hs.2.2.2.1 a (by rw [hsa]; exact List.mem_append_left _ ha)).2.1
  refine ⟨⟨hwf₁, LocSubst.one_wf, parLoc_relocation σ _ _ hR'nd,
    fun l hl => comp_loc σ hR'nd htp hLmap hLo hl, fun ρ hρ => comp_pos σ hR'nd htp hρ,
    fun e he => ?_, fun t ht => ?_, fun Γ hΓ => ?_, fun X hX => ?_⟩, ?_, ?_, ?_⟩
  · simp only [LocSubst.expr]
    rw [Expr.mapLocs_comp]
    exact Expr.mapLocs_congr e fun l hl => comp_loc σ hR'nd htp hLmap hLo (he l hl)
  · simp only [LocSubst.lty, LTy.mapLoc, comp_loc σ hR'nd htp hLmap hLo ht]
  · funext x
    cases hx : Γ x with
    | none => simp [LocSubst.tenv, hx]
    | some t =>
      simp [LocSubst.tenv, hx, LocSubst.lty, LTy.mapLoc, comp_loc σ hR'nd htp hLmap hLo (hΓ x t hx)]
  · simp only [LocSubst.locSet, setImage, Set.image_image]
    exact Set.image_congr fun l hl => comp_loc σ hR'nd htp hLmap hLo (hX l hl)
  · -- the census
    have hin := (bodyJudg_named (DD := DD) (Θ := Θ) hshape e₀ {a | a ∈ e₀.atomBinders.map Prod.fst}).mono_R
      (NR' := {r | r ∈ fd.scheme.quant.map Prod.snd} ∪ {r | r ∈ e₀.boundRegions}) Set.subset_union_left
    exact ⟨fd, hfd, rfl, D', hccD', HasType.namedB D' hccD' (fun r h => Or.inr (hbb r h)) (fun a ha => ha) hin,
      hin⟩
  · -- ss:inj on locations
    rintro ⟨a₁, ρ₁⟩ ⟨a₂, ρ₂⟩ ⟨ha₁, hr₁⟩ ⟨ha₂, hr₂⟩ he
    have hna : ∀ a, (a ∈ {a | a ∈ fd.scheme.quant.map Prod.fst} ∨
        a ∈ {a | a ∈ e₀.atomBinders.map Prod.fst}) → a ≠ lout.atom := by
      rintro a (h | h) rfl
      · exact hLo h
      · exact hBw _ h hLw
    have hn₁ := hna a₁ ha₁
    have hn₂ := hna a₂ ha₂
    simp only [LocSubst.one_loc] at he
    have hr₁' : ρ₁.region ≠ lout.pos.region := fun h => hr₁.elim (fun hr => hRq (h ▸ hr))
      (fun hr => hsR _ (hbs _ hr) (h ▸ hR'w))
    have hr₂' : ρ₂.region ≠ lout.pos.region := fun h => hr₂.elim (fun hr => hRq (h ▸ hr))
      (fun hr => hsR _ (hbs _ hr) (h ▸ hR'w))
    by_cases h₁ : ρ₁.region = fd.scheme.res.loc.pos.region <;>
      by_cases h₂ : ρ₂.region = fd.scheme.res.loc.pos.region
    · simp only [h₁, h₂, ↓reduceIte, Loc.mk.injEq, Pos.mk.injEq, List.append_cancel_left_eq] at he
      obtain ⟨hA, -, hP⟩ := he
      have hA' : a₁ = a₂ := by
        by_cases k₁ : a₁ = fd.scheme.res.loc.atom <;> by_cases k₂ : a₂ = fd.scheme.res.loc.atom
        · rw [k₁, k₂]
        · simp only [k₁, k₂, ↓reduceIte] at hA; exact absurd hA.symm hn₂
        · simp only [k₁, k₂, ↓reduceIte] at hA; exact absurd hA hn₁
        · simpa [k₁, k₂] using hA
      obtain ⟨r₁, p₁⟩ := ρ₁; obtain ⟨r₂, p₂⟩ := ρ₂
      simp only at h₁ h₂ hP; subst hA' hP; rw [h₁, h₂]
    · simp only [h₁, h₂, ↓reduceIte] at he
      exact absurd (congrArg (fun l : Loc => l.pos.region) he).symm hr₂'
    · simp only [h₁, h₂, ↓reduceIte] at he
      exact absurd (congrArg (fun l : Loc => l.pos.region) he) hr₁'
    · simpa [h₁, h₂] using he
  · -- ss:inj on positions
    intro ρ₁ ρ₂ hr₁ hr₂ he
    have hr₁' : ρ₁.region ≠ lout.pos.region := fun h => hRq (h ▸ hr₁)
    have hr₂' : ρ₂.region ≠ lout.pos.region := fun h => hRq (h ▸ hr₂)
    simp only [LocSubst.one_pos] at he
    by_cases h₁ : ρ₁.region = fd.scheme.res.loc.pos.region <;>
      by_cases h₂ : ρ₂.region = fd.scheme.res.loc.pos.region
    · simp only [h₁, h₂, ↓reduceIte, Pos.mk.injEq, List.append_cancel_left_eq, true_and] at he
      obtain ⟨r₁, p₁⟩ := ρ₁; obtain ⟨r₂, p₂⟩ := ρ₂
      simp only at h₁ h₂ he; rw [h₁, h₂, he]
    · simp only [h₁, h₂, ↓reduceIte] at he
      exact absurd (congrArg Pos.region he).symm hr₂'
    · simp only [h₁, h₂, ↓reduceIte] at he
      exact absurd (congrArg Pos.region he) hr₁'
    · simpa [h₁, h₂] using he

/-- `CallData`'s relocation is `σ_par`: at the output region, `a_R` after
`unOut` is `a_R` itself, `a_R` fixing the output atom and sending `L` to it. -/
theorem CallData.f_eq_parLoc (c : CallData DD Θ) :
    c.f = SigmaSplit.parLoc c.σ c.R c.lout.pos.region := by
  funext l
  unfold CallData.f SigmaSplit.parLoc
  by_cases h₁ : l.pos.region = c.lout.pos.region
  · rw [if_pos h₁, if_pos h₁]
    congr 1
    simp only [CallData.unOut]
    by_cases ha : l.atom = c.lout.atom
    · rw [if_pos ha, c.atomMap_R_L, ha, LocSubst.atomMap_other c.hL'root]
    · rw [if_neg ha]
  · rw [if_neg h₁, if_neg h₁]
    by_cases hp : c.IsPar l.pos.region
    · have hp' : c.σ.IsDomain l.pos.region ∧ l.pos.region ≠ c.R := hp
      rw [if_pos hp, if_pos hp']
    · have hp' : ¬ (c.σ.IsDomain l.pos.region ∧ l.pos.region ≠ c.R) := hp
      rw [if_neg hp, if_neg hp']

open SigmaSplit in
/-- lem:sigma-split, item ss:carry: under region adequacy's
scheme agreement at `f`'s declaration: if lem:subst-loc carries the freshened body's derivation by
`σ_out` (`D₂`, clause-complete), then `σ_par` carries the result — at `σ_par`'s
images of its variable environment, complete-location set, term and result type,
its location-constraint and allocation environments and its pending and
consumable sets left at `σ_out`'s images — and the composite is `σ`'s own
action on those four objects. The call's own premises (its value premises and
output type) are read, as the proof reads them. -/
theorem lem_sigma_split_carry {whole : Expr} {Lm : Atom} {Rm : Region}
    (hsb : SinglyBound whole FD Lm Rm)
    {f : Var} {ts : Scheme} {xs : List Var} {body : Expr} (hfun : FunctionLookup FD f ts xs body)
    (hok : ∀ fd ∈ FD, fd.name = f → ∃ h : FunOk DD FD Θ fd, h.BodyCC)
    {S : Store} {M : MEnv} {s rest : Supply} {e₀ : Expr}
    (hs : s.FreshFor FD Θ S M whole) (hfr : freshenE Ren.id s body = some (e₀, rest))
    {locs : List Loc} {vs : List Val} {lout : Loc} {τro : Ty} (hshapeA : ts.Shaped vs.length)
    (hlocs : locs.length = vs.length + 1)
    (hcons : ∀ i κ (hi : i < ts.quant.length) (hκ : κ < ts.quant.length)
      (hi' : i < locs.length) (hκ' : κ < locs.length),
      ts.quant[i].2 = ts.quant[κ].2 → locs[i].pos = locs[κ].pos)
    (hout : locs[vs.length]? = some lout)
    (hR : Θ lout.pos.region = some τro) (hτ : TypeAt DD τro lout.pos.path ts.res.ty)
    {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    (Dargs : (i : Fin vs.length) → HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A, N, U, .val vs[i],
      ⟨(ts.args.getD i ts.res).ty, locs.getD i lout⟩⟩)
    (hlw : ∀ l ∈ locs, l ∈ whole.locs) {fd : FunDecl} (hfd : fd ∈ FD) (hfdn : fd.name = f)
    (hadq : (∀ t ∈ fd.scheme.args, Θ t.loc.pos.region = some t.ty) ∧
      Θ fd.scheme.res.loc.pos.region = some fd.scheme.res.ty)
    (D₂ : HasType DD FD Θ
      ⟨(sigmaOut fd lout).tenv (bodyJudg DD Θ fd e₀).Γ, (sigmaOut fd lout).locSet (bodyJudg DD Θ fd e₀).Sg,
        (sigmaOut fd lout).cenv (bodyJudg DD Θ fd e₀).C, (sigmaOut fd lout).aenv (bodyJudg DD Θ fd e₀).A,
        (sigmaOut fd lout).locSet (bodyJudg DD Θ fd e₀).N, (sigmaOut fd lout).locSet (bodyJudg DD Θ fd e₀).U,
        (sigmaOut fd lout).aenv (bodyJudg DD Θ fd e₀).A', (sigmaOut fd lout).locSet (bodyJudg DD Θ fd e₀).N',
        (sigmaOut fd lout).locSet (bodyJudg DD Θ fd e₀).U', (sigmaOut fd lout).expr e₀,
        (sigmaOut fd lout).lty (bodyJudg DD Θ fd e₀).t⟩)
    (hcc₂ : D₂.ClauseComplete) :
    ∃ D₃ : HasType DD FD Θ
      ⟨fun x => ((sigmaOut fd lout).tenv (bodyJudg DD Θ fd e₀).Γ x).map
          (LTy.mapLoc (parLoc ⟨ts.quant, locs⟩ ts.res.loc.pos.region lout.pos.region)),
        parLoc ⟨ts.quant, locs⟩ ts.res.loc.pos.region lout.pos.region ''
          (sigmaOut fd lout).locSet (bodyJudg DD Θ fd e₀).Sg,
        (sigmaOut fd lout).cenv (bodyJudg DD Θ fd e₀).C, (sigmaOut fd lout).aenv (bodyJudg DD Θ fd e₀).A,
        (sigmaOut fd lout).locSet (bodyJudg DD Θ fd e₀).N, (sigmaOut fd lout).locSet (bodyJudg DD Θ fd e₀).U,
        (sigmaOut fd lout).aenv (bodyJudg DD Θ fd e₀).A', (sigmaOut fd lout).locSet (bodyJudg DD Θ fd e₀).N',
        (sigmaOut fd lout).locSet (bodyJudg DD Θ fd e₀).U',
        ((sigmaOut fd lout).expr e₀).mapLocs (parLoc ⟨ts.quant, locs⟩ ts.res.loc.pos.region lout.pos.region) id,
        ((sigmaOut fd lout).lty (bodyJudg DD Θ fd e₀).t).mapLoc
          (parLoc ⟨ts.quant, locs⟩ ts.res.loc.pos.region lout.pos.region)⟩,
      D₃.ClauseComplete ∧
      (fun x => ((sigmaOut fd lout).tenv (bodyJudg DD Θ fd e₀).Γ x).map
          (LTy.mapLoc (parLoc ⟨ts.quant, locs⟩ ts.res.loc.pos.region lout.pos.region))) =
        (⟨ts.quant, locs⟩ : LocSubst).tenv (bodyJudg DD Θ fd e₀).Γ ∧
      parLoc ⟨ts.quant, locs⟩ ts.res.loc.pos.region lout.pos.region ''
          (sigmaOut fd lout).locSet (bodyJudg DD Θ fd e₀).Sg =
        (⟨ts.quant, locs⟩ : LocSubst).locSet (bodyJudg DD Θ fd e₀).Sg ∧
      ((sigmaOut fd lout).expr e₀).mapLocs (parLoc ⟨ts.quant, locs⟩ ts.res.loc.pos.region lout.pos.region) id =
        (⟨ts.quant, locs⟩ : LocSubst).expr e₀ ∧
      ((sigmaOut fd lout).lty (bodyJudg DD Θ fd e₀).t).mapLoc
          (parLoc ⟨ts.quant, locs⟩ ts.res.loc.pos.region lout.pos.region) = ⟨ts.res.ty, lout⟩ := by
  obtain ⟨fd₂, hfd₂, hn₂, hts₂, -, hb₂, -, D', -, hccD', -, -⟩ :=
    funBody_subst_fresh_discharge hsb hfun hok hs hfr
  obtain ⟨fd', hfd', hname', hts, hxs, hbody, huniq⟩ := hfun
  have e₁ := huniq fd hfd hfdn
  have e₂ := huniq fd₂ hfd₂ hn₂
  subst fd' fd₂
  subst hts hbody
  obtain ⟨hokf, hccb⟩ := hok fd hfd hfdn
  obtain ⟨hshape, hatoms⟩ := hokf.facts
  have hlo : lout ∈ locs := List.mem_of_getElem? hout
  obtain ⟨i, hi, hfdi⟩ := List.getElem_of_mem hfd
  have hdecl := hsb.2.2.2.2 i hi
  rw [hfdi] at hdecl
  obtain ⟨hdA, hdR, -, -⟩ := hdecl
  have hAw : ∀ q ∈ fd.scheme.quant, q.1 ∉ whole.atoms := fun q hq =>
    (hdA q.1 (List.mem_append_left _ (List.mem_map_of_mem hq))).1
  have hRw : ∀ q ∈ fd.scheme.quant, q.2 ∉ whole.regions := fun q hq =>
    (hdR q.2 (List.mem_append_left _ (List.mem_dedup.2 (List.mem_map_of_mem hq)))).1
  have hn : vs.length < fd.scheme.quant.length := by rw [hshapeA.1]; omega
  have htyp : ∀ k (hk : k < fd.scheme.quant.length) (hk' : k < locs.length), ∃ τk τ',
      Θ fd.scheme.quant[k].2 = some τk ∧ Θ locs[k].pos.region = some τ' ∧
        TypeAt DD τ' locs[k].pos.path τk := by
    intro k hk hk'
    by_cases hkn : k < vs.length
    · have hargs : k < fd.scheme.args.length := by rw [hshapeA.2.1]; exact hkn
      obtain ⟨τ', hθ', ht'⟩ := lem_located_coherent (Dargs ⟨k, hkn⟩) ((Dargs ⟨k, hkn⟩).cc_val trivial)
      have hloc : fd.scheme.args[k].loc = Loc.root fd.scheme.quant[k].1 fd.scheme.quant[k].2 :=
        hshapeA.2.2.1 k hkn hargs hk
      have hθk := hadq.1 _ (List.getElem_mem hargs)
      rw [hloc] at hθk
      refine ⟨_, τ', hθk, ?_, ?_⟩
      · simpa [List.getD_eq_getElem?_getD, hk'] using hθ'
      · simpa [List.getD_eq_getElem?_getD, hk', hargs] using ht'
    · have hkeq : k = vs.length := by omega
      subst hkeq
      have hres := hshapeA.2.2.2 hk
      have hθr := hadq.2
      rw [hres] at hθr
      rw [List.getElem?_eq_getElem hk'] at hout
      rw [Option.some.inj hout]
      exact ⟨_, _, hθr, hR, hτ⟩
  let c : CallData DD Θ := CallData.ofApp (whole := whole) hatoms hshapeA hlocs hcons hout hRw hAw
    (hlw _ hlo) htyp
  have hbind := freshenE_atomBinders _ _ _ _ _ hfr
  have hPs : ∀ a ∈ s.atoms, FreshAtomDyn FD M whole a := hs.2.2.2.1
  -- the freshened body's region binders are supply regions (`freshen_bare_supply`)
  obtain ⟨hbb, hbs⟩ := freshen_bare_supply D' hccD'
    (fun R => bootA_ne_unstarted (DD := DD) (Θ := Θ) _ _ R) hfr
  have hsR : ∀ R ∈ s.regions, R ∉ whole.regions := fun R h => (hs.2.2.2.2.1 R h).2.2.1
  have hsF : ∀ R ∈ s.regions, R ∉ funsRegions FD := fun R h => (hs.2.2.2.2.1 R h).2.2.2.1
  have hquantR : ∀ r ∈ fd.scheme.quant.map Prod.snd, r ∈ funsRegions FD := by
    intro r hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
    simp only [funsRegions, List.mem_flatMap]
    exact ⟨fd, hfd, by
      simp only [FunDecl.regions, locRegions, List.map_append, List.mem_append]
      exact Or.inl (Or.inl (List.mem_map.2 ⟨Loc.root q.1 q.2, by
        simp only [Scheme.locs, List.mem_append, List.mem_map]; exact Or.inl (Or.inl ⟨q, hq, rfl⟩), rfl⟩))⟩
  have hrb₀ : ∀ R ∈ e₀.boundRegions, R ∉ c.σ.roots.map Prod.snd ∧ ∀ t ∈ c.σ.targets, t.pos.region ≠ R :=
    fun R hR => ⟨fun h => hsF R (hbs R hR) (hquantR R h), fun t ht he => hsR R (hbs R hR)
      (he ▸ List.mem_append_left _ (List.mem_map_of_mem (f := fun l : Loc => l.pos.region) (hlw t ht)))⟩
  have hresl : fd.scheme.res.loc = Loc.root c.L c.R := by
    have hres := hshapeA.2.2.2 hn
    show fd.scheme.res.loc = Loc.root fd.scheme.res.loc.atom fd.scheme.res.loc.pos.region
    rw [hres]; rfl
  have hquantF : ∀ a ∈ fd.scheme.quant.map Prod.fst, a ∈ funsAtoms FD := by
    intro a ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
    simp only [funsAtoms, List.mem_flatMap]
    exact ⟨fd, hfd, by
      simp only [FunDecl.atoms, locAtoms, List.map_append, List.mem_append]
      exact Or.inl (List.mem_map.2 ⟨Loc.root q.1 q.2, by
        simp only [Scheme.locs, List.mem_append, List.mem_map]; exact Or.inl (Or.inl ⟨q, hq, rfl⟩), rfl⟩)⟩
  obtain ⟨D₃, -, hcc₃⟩ := ap_stage_par c rfl hresl hshape {a | a ∈ s.atoms}
    (fun a ha => by show a ∈ s.atoms; rw [hbind]; exact List.mem_append_left _ ha)
    ((List.nodup_append.1 (hbind ▸ hs.1)).1) hrb₀
    (fun a ha hq => (hPs a ha).2.2 (hquantF a hq))
    (fun a ha t ht he => (hPs a ha).2.1 (he ▸ List.mem_map_of_mem (hlw t ht))) D₂ hcc₂
  have hf : c.reloc.f = parLoc ⟨fd.scheme.quant, locs⟩ fd.scheme.res.loc.pos.region lout.pos.region :=
    c.f_eq_parLoc
  -- the composite is σ's action (the census places every location at a domain region)
  have hB : ∀ a ∈ e₀.atomBinders.map Prod.fst, a ∈ {a | a ∈ s.atoms} := fun a ha => by
    show a ∈ s.atoms; rw [hbind]; exact List.mem_append_left _ ha
  have hcen := D'.namedB hccD' (fun r h => Or.inr (hbs r (hbb r h))) hB
    ((bodyJudg_named (DD := DD) (Θ := Θ) hshape e₀ {a | a ∈ s.atoms}).mono_R
      (NR' := {R | R ∈ fd.scheme.quant.map Prod.snd} ∪ {R | R ∈ s.regions}) Set.subset_union_left)
  have hL'w : lout.atom ∈ whole.atoms := List.mem_map_of_mem (hlw _ hlo)
  have hne : ∀ a, (a ∈ fd.scheme.quant.map Prod.fst ∨ a ∈ s.atoms) → a ≠ lout.atom := by
    rintro a (h | h) rfl
    · obtain ⟨q, hq, he⟩ := List.mem_map.1 h; exact hAw q hq (he ▸ hL'w)
    · exact (hPs _ h).2.1 hL'w
  have hcomp : ∀ l : Loc, (l.pos.region ∈ fd.scheme.quant.map Prod.snd ∨ l.pos.region ∈ s.regions) →
      (l.atom ∈ fd.scheme.quant.map Prod.fst ∨ l.atom ∈ s.atoms) →
      c.reloc.f (c.out.loc l) = (⟨fd.scheme.quant, locs⟩ : LocSubst).loc l := by
    rintro l (hr | hr) ha
    · exact c.comp_loc hr (hne _ ha)
    · exact c.comp_loc_fix (fun h => hsF _ hr (hquantR _ h)) (fun h => hsR _ hr (h ▸
        List.mem_append_left _ (List.mem_map_of_mem (f := fun l : Loc => l.pos.region) (hlw _ hlo))))
  have hroot : ∀ q ∈ fd.scheme.quant, c.reloc.f (c.out.loc (Loc.root q.1 q.2)) =
      (⟨fd.scheme.quant, locs⟩ : LocSubst).loc (Loc.root q.1 q.2) := fun q hq =>
    hcomp _ (Or.inl (List.mem_map_of_mem hq)) (Or.inl (List.mem_map_of_mem hq))
  have hparam := paramEnv_loc hshape
  have E1 : c.reloc.tenv (c.out.tenv (paramEnv fd.params fd.scheme.args)) =
      (⟨fd.scheme.quant, locs⟩ : LocSubst).tenv (paramEnv fd.params fd.scheme.args) := by
    funext x
    simp only [Reloc.tenv, LocSubst.tenv, Option.map_map]
    cases hx : paramEnv fd.params fd.scheme.args x with
    | none => rfl
    | some t =>
      obtain ⟨q, hq, hql⟩ := hparam x t hx
      simp only [Option.map_some, Function.comp_apply, Reloc.lty, LocSubst.lty, LTy.mapLoc,
        Option.some.injEq]
      show (⟨t.ty, c.reloc.f (c.out.loc t.loc)⟩ : LTy) = ⟨t.ty, _⟩
      rw [hql, hroot q (List.mem_of_mem_take hq)]
  have E2 : c.reloc.locSet (c.out.locSet
      {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2}) =
      (⟨fd.scheme.quant, locs⟩ : LocSubst).locSet
        {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2} := by
    simp only [Reloc.locSet, LocSubst.locSet, setImage, Set.image_image]
    refine Set.image_congr fun l hl => ?_
    obtain ⟨q, hq, rfl⟩ := hl
    exact hroot q (List.mem_of_mem_take hq)
  have E3 : c.reloc.expr (c.out.expr e₀) = (⟨fd.scheme.quant, locs⟩ : LocSubst).expr e₀ := by
    simp only [Reloc.expr, LocSubst.expr]
    rw [Expr.mapLocs_comp]
    refine Expr.mapLocs_congr e₀ fun l hl => ?_
    obtain ⟨ha, hr⟩ := hcen l (Or.inl hl)
    exact hcomp l hr ha
  have E4 : c.reloc.lty (c.out.lty fd.scheme.res) = ⟨fd.scheme.res.ty, lout⟩ := by
    have hres := hshapeA.2.2.2 hn
    have hq := List.getElem_mem hn
    simp only [Reloc.lty, LocSubst.lty, LTy.mapLoc]
    show (⟨fd.scheme.res.ty, c.reloc.f (c.out.loc fd.scheme.res.loc)⟩ : LTy) = _
    rw [hres, hroot _ hq, ← hres]
    congr 1
    have e₁ : (⟨fd.scheme.quant, locs⟩ : LocSubst).loc fd.scheme.res.loc =
        (⟨c.σ.atomMap c.R c.L, c.lout.pos.extend []⟩ : Loc) := by
      simp only [LocSubst.loc]
      show (match c.σ.targetPos fd.scheme.res.loc.pos.region with
        | some ρ' => (⟨c.σ.atomMap fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom,
            ρ'.extend fd.scheme.res.loc.pos.path⟩ : Loc)
        | none => fd.scheme.res.loc) = _
      rw [show fd.scheme.res.loc.pos.region = c.R from rfl, c.targetPos_R, hresl]; rfl
    rw [e₁, c.atomMap_R_L]; simp only [Pos.extend, List.append_nil]; rfl
  -- restate step 3's components as `σ_par`'s images
  have P1 : c.reloc.tenv (c.out.tenv (paramEnv fd.params fd.scheme.args)) =
      fun x => ((sigmaOut fd lout).tenv (paramEnv fd.params fd.scheme.args) x).map
        (LTy.mapLoc (parLoc ⟨fd.scheme.quant, locs⟩ fd.scheme.res.loc.pos.region lout.pos.region)) := by
    have hl : c.reloc.lty = LTy.mapLoc
        (parLoc ⟨fd.scheme.quant, locs⟩ fd.scheme.res.loc.pos.region lout.pos.region) := by
      funext t; simp only [Reloc.lty]; rw [hf]
    funext x; simp only [Reloc.tenv, hl]; rfl
  have P2 : c.reloc.locSet (c.out.locSet
      {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2}) =
      parLoc ⟨fd.scheme.quant, locs⟩ fd.scheme.res.loc.pos.region lout.pos.region ''
        (sigmaOut fd lout).locSet {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2} := by
    simp only [Reloc.locSet]; rw [hf]; rfl
  have P3 : c.reloc.expr (c.out.expr e₀) =
      ((sigmaOut fd lout).expr e₀).mapLocs
        (parLoc ⟨fd.scheme.quant, locs⟩ fd.scheme.res.loc.pos.region lout.pos.region) id := by
    simp only [Reloc.expr]; rw [hf]; rfl
  have P4 : c.reloc.lty (c.out.lty fd.scheme.res) =
      ((sigmaOut fd lout).lty fd.scheme.res).mapLoc
        (parLoc ⟨fd.scheme.quant, locs⟩ fd.scheme.res.loc.pos.region lout.pos.region) := by
    simp only [Reloc.lty]; rw [hf]; rfl
  refine ⟨HasType.cast (by dsimp only [bodyJudg]; rw [P1, P2, P3, P4]; rfl) D₃,
    HasType.cast_cc _ _ hcc₃, ?_, ?_, ?_, ?_⟩
  · dsimp only [bodyJudg]; rw [← P1, E1]
  · dsimp only [bodyJudg]; rw [← P2, E2]
  · rw [← P3, E3]
  · dsimp only [bodyJudg]; rw [← P4, E4]

end SoCal
