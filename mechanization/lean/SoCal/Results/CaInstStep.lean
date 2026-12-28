/-
D-Let-Val, D-Case and D-App against def:value-subst and the raw step contract.

Results. The contractum of each of `BStep.letVal`, `FStep.letVal`,
`BStep.case`, `FStep.case` is a result (`IsResult`) of the rule's value
substitution, at the transition's freshness (`FreshNameDyn`): the plain
contractions give the plain replacement, the clash contractions a
capture-avoiding instance whose renamed binders bear supply names, which occur
nowhere in the subject and are fresh for the transition. D-Case's subject is
the selected branch opened along its annotation atoms, whose atoms include the
rule's fresh atoms `Lfs`; the supply avoids them (`hsL`). D-App's value
substitution `(Freshen e)σ[x⃗/v⃗]` never clashes (`BStep.app_noClash`): Freshen
gives every binder a supply name, `σ` moves no binder atom (a supply atom is
not a declaration's quantified atom) and no `letregion` region, and the
arguments' names occur in the complete term. So its contractum is the plain
replacement, the only result (`BStep.app_isResult`), on raw terms as well.

Coverage. Whenever the premises of D-Let-Val or D-Case that both halves share
hold at a redex (configuration with finite maps, as `freshen_exists` assumes;
for D-Case, as for every store read, a write-once store `hwo`),
a contraction exists: the plain one without a clash, the clash one with one;
D-Ctx lifts it (`letVal_step_exists`, `case_step_exists`).

Exclusivity. The plain and clash halves disagree on `Clash`, so they never both
apply to one redex (`letVal_exclusive`); at D-Case, the clash depends only on
the selected clause and the scrutinee's region (`case_clash_iff`), and the
store read is single-valued at the write-once store both halves ask for, so
a plain and a clash contraction never both apply (`case_exclusive`).
-/
import SoCal.Results.CaInst
import SoCal.Results.NoClash
import SoCal.Results.SyntaxFacts
import SoCal.Results.SubstFreshRegion
import SoCal.Results.StepInversion
import SoCal.Results.VWFFun

namespace SoCal

variable {DD : Decls} {FD : List FunDecl}

/-! ### Names -/

theorem Expr.NamesSub.trans {e₁ e₂ e₃ : Expr} (h₁ : Expr.NamesSub e₁ e₂) (h₂ : Expr.NamesSub e₂ e₃) :
    Expr.NamesSub e₁ e₃ :=
  ⟨fun a h => h₂.atoms a (h₁.atoms a h), fun R h => h₂.regions R (h₁.regions R h),
    fun x h => h₂.vars x (h₁.vars x h)⟩

/-- Under D-Ctx, the redex's names occur in the complete term. -/
theorem Ctx.namesSub_fill (r : Expr) : ∀ E : Ctx, Expr.NamesSub r (E.fill r)
  | .hole => ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
  | .letC x t E e₂ => (Ctx.namesSub_fill r E).trans (Expr.NamesSub.letE_left x t (E.fill r) e₂)

theorem Expr.NamesSub.letE_val_right (x : Var) (t : LTy) (v : Val) (e₂ : Expr) :
    Expr.NamesSub e₂ (.letE x t (.val v) e₂) where
  atoms a h := by
    simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append, List.mem_cons,
      List.mem_append] at h ⊢
    exact Or.inr (Or.inr h)
  regions R h := by
    simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
      List.mem_cons, List.mem_append] at h ⊢
    tauto
  vars y h := by
    simp only [Expr.allVars, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inr h)

theorem Pat.listLocs_of_mem {p : Pat} : ∀ {ps : List Pat}, p ∈ ps → ∀ l ∈ p.locs, l ∈ Pat.listLocs ps
  | [], h => by simp at h
  | q :: ps, h => by
    intro l hl
    simp only [Pat.listLocs, List.mem_append]
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inl hl
    · exact Or.inr (Pat.listLocs_of_mem h l hl)

theorem Pat.listBareRegions_of_mem {p : Pat} : ∀ {ps : List Pat}, p ∈ ps →
    ∀ R ∈ p.bareRegions, R ∈ Pat.listBareRegions ps
  | [], h => by simp at h
  | q :: ps, h => by
    intro R hR
    simp only [Pat.listBareRegions, List.mem_append]
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inl hR
    · exact Or.inr (Pat.listBareRegions_of_mem h R hR)

theorem Pat.listAllVars_of_mem {p : Pat} : ∀ {ps : List Pat}, p ∈ ps → ∀ x ∈ p.allVars, x ∈ Pat.listAllVars ps
  | [], h => by simp at h
  | q :: ps, h => by
    intro x hx
    simp only [Pat.listAllVars, List.mem_append]
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inl hx
    · exact Or.inr (Pat.listAllVars_of_mem h x hx)

/-- A clause's branch names nothing its `case` does not. -/
theorem Expr.NamesSub.case_branch {v : Val} {pats : List Pat} {κ : ℕ} {K : Con} {bs : List (Var × LTy)}
    {eκ : Expr} (hpat : pats[κ]? = some (.mk K bs eκ)) : Expr.NamesSub eκ (.case v pats) := by
  have hmem : Pat.mk K bs eκ ∈ pats := List.mem_of_getElem? hpat
  refine ⟨fun a h => ?_, fun R h => ?_, fun x h => ?_⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h
    exact List.mem_map_of_mem (f := fun l : Loc => l.atom) (by
      simp only [Expr.locs, List.mem_append]
      exact Or.inr (Pat.listLocs_of_mem hmem l (by simp [Pat.locs, hl])))
  · simp only [Expr.regions, locRegions, List.mem_append, List.mem_map] at h ⊢
    rcases h with ⟨l, hl, rfl⟩ | h
    · exact Or.inl ⟨l, by
        simp only [Expr.locs, List.mem_append]
        exact Or.inr (Pat.listLocs_of_mem hmem l (by simp [Pat.locs, hl])), rfl⟩
    · exact Or.inr (by
        simp only [Expr.bareRegions]
        exact Pat.listBareRegions_of_mem hmem R (by simpa [Pat.bareRegions] using h))
  · simp only [Expr.allVars, List.mem_append]
    exact Or.inr (Pat.listAllVars_of_mem hmem x (by simp [Pat.allVars, h]))

theorem Expr.allVars_openAtoms (e : Expr) (ps : List (Atom × Atom)) : (e.openAtoms ps).allVars = e.allVars := by
  rw [← Expr.allVars_mapLocs (fun _ => (⟨⟨0⟩, ⟨⟨0⟩, []⟩⟩ : Loc)) id (e.openAtoms ps), Expr.erase_openAtoms,
    Expr.allVars_mapLocs]

/-- The names of a supply fit for a transition are fresh for it. -/
theorem Supply.FreshFor.freshName {Θ : Theta} {S : Store} {M : MEnv} {whole : Expr} {s : Supply}
    (hs : s.FreshFor FD Θ S M whole) : ∀ n ∈ s.names, FreshNameDyn FD Θ S M whole n := by
  intro n hn
  simp only [Supply.names, List.mem_append, List.mem_map] at hn
  rcases hn with (⟨a, ha, rfl⟩ | ⟨R, hR, rfl⟩) | ⟨x, hx, rfl⟩
  · exact hs.2.2.2.1 a ha
  · exact hs.2.2.2.2.1 R hR
  · exact hs.2.2.2.2.2 x hx

/-! ### Results -/

/-- The plain D-Let-Val contractum is a result of `e₂[v₁/x]`. -/
theorem BStep.letVal_isResult {whole : Expr} {Θ : Theta} {S : Store} {M : MEnv} {x : Var} {t : LTy}
    {v₁ : Val} {e₂ : Expr} {Θ' : Theta} {S' : Store} {M' : MEnv} {r' : Expr}
    (B : BStep DD FD whole Θ S M (.letE x t (.val v₁) e₂) Θ' S' M' r') :
    IsResult (FreshNameDyn FD Θ S M whole) [x] [v₁] e₂ r' := by
  obtain ⟨-, hnc, rfl⟩ := B.letVal_guards
  exact isResult_plain hnc

/-- The clash D-Let-Val contractum is a result of `e₂[v₁/x]`: a
capture-avoiding instance whose renamed binders bear names fresh for the
transition and occurring nowhere in `e₂`. The redex's names occur in the
complete term (as under D-Ctx, `Ctx.namesSub_fill`). -/
theorem FStep.letVal_isResult {whole : Expr} {Θ : Theta} {S : Store} {M : MEnv} {x : Var} {t : LTy}
    {v₁ : Val} {e₂ : Expr} {Θ' : Theta} {S' : Store} {M' : MEnv} {r' : Expr}
    (F : FStep DD FD whole Θ S M (.letE x t (.val v₁) e₂) Θ' S' M' r')
    (hsub : Expr.NamesSub (.letE x t (.val v₁) e₂) whole) :
    IsResult (FreshNameDyn FD Θ S M whole) [x] [v₁] e₂ r' := by
  cases F with
  | letVal x t v₁ e₂ e₀ s rest hcd hclash hs hfr =>
    have hnc : ¬ Clash [v₁] e₀ := freshen_noClash hs hfr
      (fun v hv y hy => by
        simp only [List.mem_singleton] at hv; subst hv
        exact hsub.vars y (by simp [Expr.allVars, hy]))
      (fun v hv l hl hm => by
        simp only [List.mem_singleton] at hv; subst hv
        exact (hs.2.2.2.1 _ hm).2.1 (hsub.atoms _ (by
          simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append, List.mem_cons,
            List.mem_append, List.mem_map]
          exact Or.inr (Or.inl ⟨l, hl, rfl⟩))))
      (fun v hv l hl => by
        simp only [List.mem_singleton] at hv; subst hv
        exact hsub.regions _ (by
          simp only [Expr.regions, Expr.locs, locRegions, List.map_cons, List.map_append, List.mem_cons,
            List.mem_append, List.mem_map]
          exact Or.inl (Or.inr (Or.inl ⟨l, hl, rfl⟩))))
    have h₂ := (Expr.NamesSub.letE_val_right x t v₁ e₂).trans hsub
    exact isResult_freshen hfr ⟨hs.1, hs.2.1, hs.2.2.1⟩
      (fun a ha h => (hs.2.2.2.1 a ha).2.1 (h₂.atoms a h))
      (fun R hR h => (hs.2.2.2.2.1 R hR).2.2.1 (h₂.regions R h))
      (fun y hy h => (hs.2.2.2.2.2 y hy).1 (h₂.vars y h))
      hs.freshName hclash hnc

/-- D-Case's substituted values: the field locations `⟨L_{f,h}^{ρ_h}⟩`. -/
def caseVals (ls : Loc) (K : Con) (m n : ℕ) (Lfs : List Atom) : List Val :=
  (List.range n).map fun h => .locval ⟨Lfs.getD h ⟨0⟩, casePos ls.pos K m h⟩

/-- Fresh for D-Case's transition: fresh for the transition and not one of the
rule's own fresh atoms `Lfs` (def:fresh-dynamic: when one rule picks several
names, each later pick avoids the names already chosen). -/
def caseFresh (FD : List FunDecl) (Θ : Theta) (S : Store) (M : MEnv) (whole : Expr) (Lfs : List Atom)
    (n : SName) : Prop :=
  FreshNameDyn FD Θ S M whole n ∧ n ∉ Lfs.map SName.atom

theorem casePos_region (ρs : Pos) (K : Con) (m h : ℕ) : (casePos ρs K m h).region = ρs.region := by
  unfold casePos; split_ifs <;> rfl

/-- The plain D-Case contractum is a result of the opened branch's
substitution, at the selected clause. -/
theorem BStep.case_isResult {whole : Expr} {Θ : Theta} {S : Store} {M : MEnv} {ls : Loc} {pats : List Pat}
    {Θ' : Theta} {S' : Store} {M' : MEnv} {r' : Expr}
    (B : BStep DD FD whole Θ S M (.case (.locval ls) pats) Θ' S' M' r') :
    ∃ (K : Con) (bs : List (Var × LTy)) (eκ : Expr) (κ m : ℕ) (Lfs : List Atom),
      pats[κ]? = some (.mk K bs eκ) ∧ Lfs.length = bs.length ∧ (∀ a ∈ Lfs, FreshAtomDyn FD M whole a) ∧
      IsResult (caseFresh FD Θ S M whole Lfs) (bs.map (·.1)) (caseVals ls K m bs.length Lfs)
        (eκ.openAtoms ((bs.map (·.2.loc.atom)).zip Lfs)) r' := by
  obtain ⟨K, bs, eκ, κ, m, n, Lfs, hpat, hn, hLfs, -, hfresh, -, -, -, -, hnc, rfl⟩ := B.case_guards
  subst hn
  exact ⟨K, bs, eκ, κ, m, Lfs, hpat, hLfs, hfresh, isResult_plain hnc⟩

/-- The clash D-Case contractum is a result of the opened branch's
substitution: its renamed binders bear supply names, which occur nowhere in the
opened branch, are fresh for the transition, and are not the rule's own fresh
atoms `Lfs` (`caseFresh`, from `hsL`). -/
theorem FStep.case_isResult {whole : Expr} {Θ : Theta} {S : Store} {M : MEnv} {ls : Loc} {pats : List Pat}
    {Θ' : Theta} {S' : Store} {M' : MEnv} {r' : Expr}
    (F : FStep DD FD whole Θ S M (.case (.locval ls) pats) Θ' S' M' r')
    (hsub : Expr.NamesSub (.case (.locval ls) pats) whole) :
    ∃ (K : Con) (bs : List (Var × LTy)) (eκ : Expr) (κ m : ℕ) (Lfs : List Atom),
      pats[κ]? = some (.mk K bs eκ) ∧ Lfs.length = bs.length ∧ (∀ a ∈ Lfs, FreshAtomDyn FD M whole a) ∧
      IsResult (caseFresh FD Θ S M whole Lfs) (bs.map (·.1)) (caseVals ls K m bs.length Lfs)
        (eκ.openAtoms ((bs.map (·.2.loc.atom)).zip Lfs)) r' := by
  cases F with
  | case ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs e₀ s rest hc hread hK hpat huniq hn hbty hm hp
      hd₀ hcj fac hd hf₀ self hLfs hLnd hfresh hpos hxnd hand hcd hclash hs hsL hfr =>
    have hnc : ¬ Clash (caseVals ls K m τs.length Lfs) e₀ := freshen_noClash hs hfr
      (fun v hv y hy => by
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 hv
        simp [Val.vars] at hy)
      (fun v hv l hl hm => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hv
        simp only [Val.locs, List.mem_singleton] at hl; subst hl
        refine hsL _ hm ?_
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by have := List.mem_range.1 hk; omega)]
        exact List.getElem_mem _)
      (fun v hv l hl => by
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 hv
        simp only [Val.locs, List.mem_singleton] at hl; subst hl
        rw [casePos_region]
        exact hsub.regions _ (by simp [Expr.regions, Expr.locs, Val.locs, locRegions]))
    have hb := (Expr.NamesSub.case_branch (v := .locval ls) hpat).trans hsub
    refine ⟨K, bs, eκ, κ, m, Lfs, hpat, hLfs.trans hn.symm, hfresh, ?_⟩
    rw [← hn] at hclash hnc ⊢
    exact isResult_freshen hfr ⟨hs.1, hs.2.1, hs.2.2.1⟩
      (fun a ha h => by
        rcases Expr.atoms_openAtoms h with h | h
        · exact (hs.2.2.2.1 a ha).2.1 (hb.atoms a h)
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
          exact hsL _ ha (List.of_mem_zip hq).2)
      (fun R hR h => (hs.2.2.2.2.1 R hR).2.2.1 (hb.regions R (Expr.regions_openAtoms h)))
      (fun y hy h => (hs.2.2.2.2.2 y hy).1 (hb.vars y (by rwa [Expr.allVars_openAtoms] at h)))
      (fun n hn => ⟨hs.freshName n hn, fun hm => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
        simp only [Supply.names, List.mem_append, List.mem_map, SName.atom.injEq, reduceCtorEq, and_false,
          exists_false, or_false] at hn
        obtain ⟨b, hb, rfl⟩ := hn
        exact hsL b hb ha⟩)
      hclash hnc

/-! ### D-App -/

/-- The quantified atoms of a looked-up scheme are atoms of the declarations. -/
theorem FunctionLookup.quant_atoms {f : Var} {ts : Scheme} {xs : List Var} {e : Expr}
    (h : FunctionLookup FD f ts xs e) : ∀ q ∈ ts.quant, q.1 ∈ funsAtoms FD := by
  obtain ⟨fd, hfd, -, hts, -⟩ := h
  intro q hq
  refine List.mem_flatMap.2 ⟨fd, hfd, ?_⟩
  simp only [FunDecl.atoms, locAtoms, List.map_append, List.mem_append, List.mem_map]
  refine Or.inl ⟨Loc.root q.1 q.2, ?_, rfl⟩
  rw [hts]
  simp only [Scheme.locs, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl ⟨q, hq, rfl⟩)

/-- `σ` fixes the atom of a location whose atom is not one of its root atoms. -/
theorem LocSubst.loc_atom_of_not_root (σ : LocSubst) {l : Loc} (h : l.atom ∉ σ.roots.map Prod.fst) :
    (σ.loc l).atom = l.atom := by
  unfold LocSubst.loc
  split
  · exact atomMap_other h
  · rfl

/-- D-App's value substitution has no clash, at the rule's own lookup, supply
and `σ = ⟨ts.quant, locs⟩`: after Freshen every binder of the body bears a name
fresh for the transition, `σ` moves no binder's atom (a fresh
atom is not a quantified atom of a declaration) and no `letregion` region, and
the argument values' names occur in the complete term. -/
theorem BStep.app_noClash {whole : Expr} {Θ : Theta} {S : Store} {M : MEnv} {f : Var} {locs : List Loc}
    {vs : List Val} {Θ' : Theta} {S' : Store} {M' : MEnv} {r' : Expr}
    (B : BStep DD FD whole Θ S M (.app f locs vs) Θ' S' M' r')
    (hsub : Expr.NamesSub (.app f locs vs) whole) :
    ∃ (ts : Scheme) (xs : List Var) (e e₀ : Expr) (s rest : Supply),
      FunctionLookup FD f ts xs e ∧ s.FreshFor FD Θ S M whole ∧ freshenE Ren.id s e = some (e₀, rest) ∧
      r' = ((⟨ts.quant, locs⟩ : LocSubst).expr e₀).substVec xs vs ∧
      ¬ Clash vs ((⟨ts.quant, locs⟩ : LocSubst).expr e₀) := by
  cases B with
  | app f locs vs ts xs e e₀ s rest hfun hshape hxs hlocs hcons hs hfr hxnd hqnd hcd =>
    refine ⟨ts, xs, e, e₀, s, rest, hfun, hs, hfr, rfl, ?_⟩
    have hnc₀ : ¬ Clash vs e₀ := freshen_noClash hs hfr
      (fun v hv y hy => hsub.vars y (by
        simp only [Expr.allVars, List.mem_cons, List.mem_flatMap]
        exact Or.inr ⟨v, hv, hy⟩))
      (fun v hv l hl hm => (hs.2.2.2.1 _ hm).2.1 (hsub.atoms _ (by
        simp only [Expr.atoms, Expr.locs, locAtoms, List.mem_map, List.mem_append, List.mem_flatMap]
        exact ⟨l, Or.inr ⟨v, hv, hl⟩, rfl⟩)))
      (fun v hv l hl => hsub.regions _ (by
        simp only [Expr.regions, Expr.locs, locRegions, List.mem_append, List.mem_map, List.mem_flatMap]
        exact Or.inl ⟨l, Or.inr ⟨v, hv, hl⟩, rfl⟩))
    -- the binders of `e₀σ` are `e₀`'s
    have hab : (LocSubst.expr ⟨ts.quant, locs⟩ e₀).atomBinders.map Prod.fst = e₀.atomBinders.map Prod.fst := by
      refine Expr.abFst_mapLocs _ id e₀ (fun l _ hl => LocSubst.loc_atom_of_not_root _ (fun hr => ?_))
      have hsa : l.atom ∈ s.atoms := by
        rw [freshenE_atomBinders e _ _ _ _ hfr]; exact List.mem_append_left _ hl
      obtain ⟨q, hq, hqa⟩ := List.mem_map.1 hr
      exact (hs.2.2.2.1 _ hsa).2.2 (hqa ▸ hfun.quant_atoms q hq)
    have hrb : (LocSubst.expr ⟨ts.quant, locs⟩ e₀).regionBinders.map Prod.fst =
        e₀.regionBinders.map Prod.fst := by
      simp only [LocSubst.expr, Expr.regionBinders_mapLocs', List.map_map]; rfl
    have hbv : (LocSubst.expr ⟨ts.quant, locs⟩ e₀).bvars = e₀.bvars := Expr.bvars_mapLocs _ _ e₀
    intro hc
    apply hnc₀
    rcases hc with h | h | h
    · left; rwa [hbv] at h
    · right; left; rwa [hab] at h
    · right; right; rwa [hrb] at h

/-- The D-App contractum is a result of the value substitution
`(Freshen e)σ[x⃗/v⃗]` (def:value-subst), at the transition's freshness, where
`Function(f) = (ts, x⃗, e)`, `σ` is the call's `⟨ts.quant, locs⟩` and `Freshen e`
is `freshenE` with the step's fit supply: no binder clashes, so it is the plain
replacement, the only result. The redex's names occur in the complete term (as
under D-Ctx, `Ctx.namesSub_fill`). -/
theorem BStep.app_isResult {whole : Expr} {Θ : Theta} {S : Store} {M : MEnv} {f : Var} {locs : List Loc}
    {vs : List Val} {Θ' : Theta} {S' : Store} {M' : MEnv} {r' : Expr}
    (B : BStep DD FD whole Θ S M (.app f locs vs) Θ' S' M' r')
    (hsub : Expr.NamesSub (.app f locs vs) whole) :
    ∃ (ts : Scheme) (xs : List Var) (e e₀ : Expr) (s rest : Supply),
      FunctionLookup FD f ts xs e ∧ s.FreshFor FD Θ S M whole ∧ freshenE Ren.id s e = some (e₀, rest) ∧
      IsResult (FreshNameDyn FD Θ S M whole) xs vs ((⟨ts.quant, locs⟩ : LocSubst).expr e₀) r' := by
  obtain ⟨ts, xs, e, e₀, s, rest, hfun, hs, hfr, rfl, hnc⟩ := B.app_noClash hsub
  exact ⟨ts, xs, e, e₀, s, rest, hfun, hs, hfr, isResult_plain hnc⟩

/-! ### Coverage -/

/-- A fit supply, long enough to freshen `e`, whose atoms also avoid the atoms
`L` (the names a rule has already picked). -/
theorem freshen_exists_avoiding {Θ : Theta} {S : Store} {M : MEnv} (hM : MapFinite M) (hΘ : Θ.Finite)
    (W e : Expr) (L : List Atom) :
    ∃ s e₀ rest, s.FreshFor FD Θ S M W ∧ (∀ a ∈ s.atoms, a ∉ L) ∧ freshenE Ren.id s e = some (e₀, rest) := by
  obtain ⟨la, hla, hnda, hfra⟩ := Atom.exists_fresh_list
    (MEnv.atoms M ∪ {a | a ∈ W.atoms} ∪ {a | a ∈ funsAtoms FD} ∪ {a | a ∈ L})
    ((((MEnv.atoms_finite hM).union (List.finite_toSet _)).union (List.finite_toSet _)).union
      (List.finite_toSet _)) e.nBind
  obtain ⟨lr, hlr, hndr, hfrr⟩ := freshRegionDyn_exists_list (FD := FD) (S := S) hM hΘ W e.nBind
  obtain ⟨lv, hlv, hndv, hfrv⟩ := freshVarDyn_exists_list (FD := FD) W e.nBind
  obtain ⟨e₀, rest, hs, -⟩ := freshenE_ok Ren.id ⟨la, lr, lv⟩ e ⟨hla.ge, hlr.ge, hlv.ge⟩
  refine ⟨⟨la, lr, lv⟩, e₀, rest, ⟨hnda, hndr, hndv, fun a ha => ?_, hfrr, hfrv⟩, fun a ha => ?_, hs⟩
  · have := hfra a ha
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2⟩
  · have := hfra a ha
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at this
    exact this.2

/-- **D-Let-Val coverage.** At a D-Let-Val redex whose continuation is
clause-distinct (the premise both halves share), the plain contraction exists
without a clash and a clash contraction exists with one. -/
theorem letVal_contraction_exists {Θ : Theta} {S : Store} {M : MEnv} (hM : MapFinite M) (hΘ : Θ.Finite)
    (whole : Expr) (x : Var) (t : LTy) (v₁ : Val) (e₂ : Expr) (hcd : e₂.ClauseDistinct) :
    (¬ Clash [v₁] e₂ → Nonempty (BStep DD FD whole Θ S M (.letE x t (.val v₁) e₂) Θ S M (e₂.subst1 x v₁))) ∧
    (Clash [v₁] e₂ → ∃ r', Nonempty (FStep DD FD whole Θ S M (.letE x t (.val v₁) e₂) Θ S M r')) := by
  refine ⟨fun hnc => ⟨BStep.letVal Θ S M x t v₁ e₂ hcd hnc⟩, fun hclash => ?_⟩
  obtain ⟨s, e₀, rest, hs, hfr⟩ := freshen_exists (FD := FD) (S := S) hM hΘ whole e₂
  exact ⟨_, ⟨FStep.letVal Θ S M x t v₁ e₂ e₀ s rest hcd hclash hs hfr⟩⟩

/-- **D-Let-Val coverage at the step relation**: D-Ctx lifts the plain
contraction (`Step.ctx`) without a clash and a clash contraction
(`Step.ctxFresh`) with one, so a step exists in every case. -/
theorem letVal_step_exists {Θ : Theta} {S : Store} {M : MEnv} (hM : MapFinite M) (hΘ : Θ.Finite)
    (E : Ctx) (x : Var) (t : LTy) (v₁ : Val) (e₂ : Expr) (hcd : e₂.ClauseDistinct) :
    ∃ r', Nonempty (Step DD FD Θ S M (E.fill (.letE x t (.val v₁) e₂)) Θ S M (E.fill r')) := by
  obtain ⟨hp, hc⟩ := letVal_contraction_exists (DD := DD) (FD := FD) (S := S) hM hΘ
    (E.fill (.letE x t (.val v₁) e₂)) x t v₁ e₂ hcd
  by_cases h : Clash [v₁] e₂
  · obtain ⟨r', ⟨F⟩⟩ := hc h
    exact ⟨r', ⟨Step.ctxFresh E Θ S M _ Θ S M r' F⟩⟩
  · obtain ⟨B⟩ := hp h
    exact ⟨_, ⟨Step.ctx E Θ S M _ Θ S M _ B⟩⟩

/-- D-Case's extended location map `M ∪ {L_{f,h}^{ρ_h} ↦ c_h}`. -/
def caseMap (M : MEnv) (ls : Loc) (K : Con) (m p n : ℕ) (Lfs : List Atom) (cj : Fin m → Cursor)
    (f : Fin (p + 1) → Cursor) : MEnv :=
  M.extendList ((List.range n).map fun h =>
    (⟨Lfs.getD h ⟨0⟩, casePos ls.pos K m h⟩,
     ((List.ofFn cj) ++ (List.ofFn fun k : Fin p => f k.castSucc)).getD h (.mk 0 fun _ => none)))

/-- **D-Case coverage.** Whenever the premises D-Case's two halves share hold
(the store read on a write-once store, the clause for `K`, the cursor threading, the fresh atoms
`Lfs`, the binder positions, and the definedness of the where-block), the
plain contraction exists without a clash and a clash contraction exists with
one, at the same location map. -/
theorem case_contraction_exists {Θ : Theta} {S : Store} {M : MEnv} (hM : MapFinite M) (hΘ : Θ.Finite)
    (whole : Expr) (ls : Loc) (pats : List Pat) (i : ℕ)
    (CF : Key → Option Cursor) (K : Con) (τ : Ty) (τs : List Ty) (κ : ℕ)
    (bs : List (Var × LTy)) (eκ : Expr) (m p : ℕ)
    (d : Fin (m + 1) → Cursor) (cj g : Fin m → Cursor) (f : Fin (p + 1) → Cursor)
    (Lfs : List Atom)
    (hc : MRes DD Θ M ls (.mk i CF))
    (hread : Holds S ls.pos i K)
    (hK : InCtors DD τ K τs)
    (hpat : pats[κ]? = some (.mk K bs eκ))
    (huniq : ∀ κ' bs' e', pats[κ']? = some (.mk K bs' e') → κ' = κ)
    (hn : bs.length = τs.length)
    (hbty : ∀ h (hh : h < bs.length) (hh' : h < τs.length), bs[h].2.ty = τs[h])
    (hm : m = numFactored τs τ)
    (hp : p = τs.length - m)
    (hd₀ : d 0 = .mk i CF)
    (hcj : ∀ j : Fin m, (d j.castSucc).proj [⟨K, j.1 + 1⟩] = some (cj j))
    (fac : (j : Fin m) → VWF DD S (ls.pos.child ⟨K, j.1 + 1⟩) (cj j) (τs.getD j τ) (g j))
    (hd : ∀ j : Fin m, d j.succ = (d j.castSucc).replace ⟨K, j.1 + 1⟩ (g j))
    (hf₀ : f 0 = (d (Fin.last m)).tagNext)
    (self : (k : Fin p) → VWF DD S ls.pos (f k.castSucc) τ (f k.succ))
    (hLfs : Lfs.length = τs.length) (hLnd : Lfs.Nodup)
    (hfresh : ∀ a ∈ Lfs, FreshAtomDyn FD M whole a)
    (hpos : ∀ h (hh : h < bs.length), (bs[h]'hh).2.loc.pos = casePos ls.pos K m h)
    (hxnd : (bs.map (·.1)).Nodup) (hand : (bs.map (·.2.loc.atom)).Nodup)
    (hcd : eκ.ClauseDistinct) (hwo : WriteOnce S) :
    (¬ Clash (caseVals ls K m τs.length Lfs) (eκ.openAtoms ((bs.map (·.2.loc.atom)).zip Lfs)) →
      Nonempty (BStep DD FD whole Θ S M (.case (.locval ls) pats) Θ S (caseMap M ls K m p τs.length Lfs cj f)
        ((eκ.openAtoms ((bs.map (·.2.loc.atom)).zip Lfs)).substVec (bs.map (·.1))
          (caseVals ls K m τs.length Lfs)))) ∧
    (Clash (caseVals ls K m τs.length Lfs) (eκ.openAtoms ((bs.map (·.2.loc.atom)).zip Lfs)) →
      ∃ r', Nonempty (FStep DD FD whole Θ S M (.case (.locval ls) pats) Θ S
        (caseMap M ls K m p τs.length Lfs cj f) r')) := by
  refine ⟨fun hnc => ⟨BStep.case Θ S M ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs hc hread hK hpat huniq hn
    hbty hm hp hd₀ hcj fac hd hf₀ self hLfs hLnd hfresh hpos hxnd hand hcd hnc rfl hwo⟩, fun hclash => ?_⟩
  obtain ⟨s, e₀, rest, hs, hsL, hfr⟩ := freshen_exists_avoiding (FD := FD) (S := S) hM hΘ whole
    (eκ.openAtoms ((bs.map (·.2.loc.atom)).zip Lfs)) Lfs
  exact ⟨_, ⟨FStep.case Θ S M ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs e₀ s rest hc hread hK hpat huniq
    hn hbty hm hp hd₀ hcj fac hd hf₀ self hLfs hLnd hfresh hpos hxnd hand hcd hclash hs hsL hfr hwo⟩⟩

/-- **D-Case coverage at the step relation**: under any evaluation context,
with the fresh atoms read against the complete term, a step exists: by
`Step.ctx` without a clash and by `Step.ctxFresh` with one. -/
theorem case_step_exists {Θ : Theta} {S : Store} {M : MEnv} (hM : MapFinite M) (hΘ : Θ.Finite)
    (E : Ctx) (ls : Loc) (pats : List Pat) (i : ℕ)
    (CF : Key → Option Cursor) (K : Con) (τ : Ty) (τs : List Ty) (κ : ℕ)
    (bs : List (Var × LTy)) (eκ : Expr) (m p : ℕ)
    (d : Fin (m + 1) → Cursor) (cj g : Fin m → Cursor) (f : Fin (p + 1) → Cursor)
    (Lfs : List Atom)
    (hc : MRes DD Θ M ls (.mk i CF))
    (hread : Holds S ls.pos i K)
    (hK : InCtors DD τ K τs)
    (hpat : pats[κ]? = some (.mk K bs eκ))
    (huniq : ∀ κ' bs' e', pats[κ']? = some (.mk K bs' e') → κ' = κ)
    (hn : bs.length = τs.length)
    (hbty : ∀ h (hh : h < bs.length) (hh' : h < τs.length), bs[h].2.ty = τs[h])
    (hm : m = numFactored τs τ)
    (hp : p = τs.length - m)
    (hd₀ : d 0 = .mk i CF)
    (hcj : ∀ j : Fin m, (d j.castSucc).proj [⟨K, j.1 + 1⟩] = some (cj j))
    (fac : (j : Fin m) → VWF DD S (ls.pos.child ⟨K, j.1 + 1⟩) (cj j) (τs.getD j τ) (g j))
    (hd : ∀ j : Fin m, d j.succ = (d j.castSucc).replace ⟨K, j.1 + 1⟩ (g j))
    (hf₀ : f 0 = (d (Fin.last m)).tagNext)
    (self : (k : Fin p) → VWF DD S ls.pos (f k.castSucc) τ (f k.succ))
    (hLfs : Lfs.length = τs.length) (hLnd : Lfs.Nodup)
    (hfresh : ∀ a ∈ Lfs, FreshAtomDyn FD M (E.fill (.case (.locval ls) pats)) a)
    (hpos : ∀ h (hh : h < bs.length), (bs[h]'hh).2.loc.pos = casePos ls.pos K m h)
    (hxnd : (bs.map (·.1)).Nodup) (hand : (bs.map (·.2.loc.atom)).Nodup)
    (hcd : eκ.ClauseDistinct) (hwo : WriteOnce S) :
    ∃ r', Nonempty (Step DD FD Θ S M (E.fill (.case (.locval ls) pats)) Θ S
      (caseMap M ls K m p τs.length Lfs cj f) (E.fill r')) := by
  obtain ⟨hpl, hcl⟩ := case_contraction_exists (DD := DD) (FD := FD) hM hΘ (E.fill (.case (.locval ls) pats))
    ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs hc hread hK hpat huniq hn hbty hm hp hd₀ hcj fac hd hf₀ self
    hLfs hLnd hfresh hpos hxnd hand hcd hwo
  by_cases h : Clash (caseVals ls K m τs.length Lfs) (eκ.openAtoms ((bs.map (·.2.loc.atom)).zip Lfs))
  · obtain ⟨r', ⟨F⟩⟩ := hcl h
    exact ⟨r', ⟨Step.ctxFresh E Θ S M _ Θ S _ r' F⟩⟩
  · obtain ⟨B⟩ := hpl h
    exact ⟨_, ⟨Step.ctx E Θ S M _ Θ S _ _ B⟩⟩

/-! ### Exclusivity -/

/-- The two halves of D-Let-Val never apply to one redex: the plain one asks no
clash, the clash one a clash. -/
theorem letVal_exclusive {whole : Expr} {Θ : Theta} {S : Store} {M : MEnv} {x : Var} {t : LTy} {v₁ : Val}
    {e₂ : Expr} {Θ₁ Θ₂ : Theta} {S₁ S₂ : Store} {M₁ M₂ : MEnv} {r₁ r₂ : Expr}
    (B : BStep DD FD whole Θ S M (.letE x t (.val v₁) e₂) Θ₁ S₁ M₁ r₁)
    (F : FStep DD FD whole Θ S M (.letE x t (.val v₁) e₂) Θ₂ S₂ M₂ r₂) : False :=
  B.letVal_guards.2.1 F.letVal_guards.2

/-- At D-Case, with fresh atoms `Lfs` (outside the branch), the substitution
clashes exactly when there is a field and the branch binds the scrutinee's
region: neither the fresh atoms nor the cursor threading matter. -/
theorem case_clash_iff {ls : Loc} {K : Con} {m n : ℕ} {Lfs : List Atom} {bs : List (Var × LTy)} {eκ : Expr}
    (hL : Lfs.length = n) (hfr : ∀ a ∈ Lfs, a ∉ eκ.atoms) :
    Clash (caseVals ls K m n Lfs) (eκ.openAtoms ((bs.map (·.2.loc.atom)).zip Lfs)) ↔
      n ≠ 0 ∧ ls.pos.region ∈ eκ.regionBinders.map Prod.fst := by
  rw [Clash.openAtoms_iff]
  constructor
  · rintro (⟨v, hv, x, hx, -⟩ | ⟨v, hv, l, hl, hb⟩ | ⟨v, hv, l, hl, hb⟩)
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hv
      simp [Val.vars] at hx
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hv
      simp only [Val.locs, List.mem_singleton] at hl; subst hl
      exfalso
      have hk' : k < Lfs.length := by have := List.mem_range.1 hk; omega
      obtain ⟨⟨a, b⟩, hab, ha⟩ := List.mem_map.1 hb
      simp only at ha
      refine hfr (Lfs.getD k ⟨0⟩) ?_ ?_
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
        exact List.getElem_mem _
      · have := Expr.atomBinders_sub eκ a b hab
        rw [ha] at this
        exact this
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hv
      simp only [Val.locs, List.mem_singleton] at hl; subst hl
      exact ⟨fun h => by subst h; simp at hk, by simpa [casePos_region] using hb⟩
  · rintro ⟨hn, hr⟩
    refine Or.inr (Or.inr ⟨_, List.mem_map.2 ⟨0, List.mem_range.2 (Nat.pos_of_ne_zero hn), rfl⟩, _,
      List.mem_singleton_self _, ?_⟩)
    rw [casePos_region]; exact hr

/-- The two halves of D-Case never apply to one redex. Both read the store at
a write-once store (`hwo`), where the read is single-valued (`Holds.unique`),
and `M` is a location map (`MEnv.WF`, the grammar's condition, as progress
assumes), where resolution is single-valued (`MRes.functional`); so both
select the same clause, and the clash test then gives the same answer for
both. -/
theorem case_exclusive {whole : Expr} {Θ : Theta} {S : Store} {M : MEnv} {ls : Loc} {pats : List Pat}
    {Θ₁ Θ₂ : Theta} {S₁ S₂ : Store} {M₁ M₂ : MEnv} {r₁ r₂ : Expr}
    (hsub : Expr.NamesSub (.case (.locval ls) pats) whole) (hM : MEnv.WF DD Θ M)
    (B : BStep DD FD whole Θ S M (.case (.locval ls) pats) Θ₁ S₁ M₁ r₁)
    (F : FStep DD FD whole Θ S M (.case (.locval ls) pats) Θ₂ S₂ M₂ r₂) : False := by
  cases B with
  | case ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs hc hread hK hpat huniq hn hbty hm hp hd₀ hcj fac hd
      hf₀ self hLfs hLnd hfresh hpos hxnd hand hcd hnc hred hwo =>
  cases F with
  | case _ _ i' CF' K' τ' τs' κ' bs' eκ' m' p' d' cj' g' f' Lfs' e₀ s rest hc' hread' hK' hpat' huniq' hn'
      hbty' hm' hp' hd₀' hcj' fac' hd' hf₀' self' hLfs' hLnd' hfresh' hpos' hxnd' hand' hcd' hclash hs hsL hfr _ =>
    have hcc := MRes.functional hM hc' hc
    simp only [Cursor.mk.injEq] at hcc
    obtain ⟨rfl, rfl⟩ := hcc
    have hKK : K' = K := Holds.unique hwo hread' hread
    subst K'
    have hκ := huniq κ' bs' eκ' hpat'
    subst κ'
    rw [hpat] at hpat'
    simp only [Option.some.injEq, Pat.mk.injEq, true_and] at hpat'
    obtain ⟨rfl, rfl⟩ := hpat'
    have hb := (Expr.NamesSub.case_branch (v := .locval ls) hpat).trans hsub
    have h₁ := (case_clash_iff (ls := ls) (K := K) (m := m) (bs := bs) hLfs
      (fun a ha h => (hfresh a ha).2.1 (hb.atoms a h))).1
    have h₂ := (case_clash_iff (ls := ls) (K := K) (m := m') (bs := bs) hLfs'
      (fun a ha h => (hfresh' a ha).2.1 (hb.atoms a h))).1 hclash
    exact hnc ((case_clash_iff (ls := ls) (K := K) (m := m) (bs := bs) hLfs
      (fun a ha h => (hfresh a ha).2.1 (hb.atoms a h))).2 ⟨by rw [← hn, hn']; exact h₂.1, h₂.2⟩)

/-! ### Opening keeps clause-distinctness

def:value-subst is defined on a clause-distinct subject; at D-Case the subject
is the opened branch while the rule's guard `hcd` is on the branch `eκ`.
Opening renames no binder and keeps every clause's binders, so the two agree. -/

mutual
theorem Expr.clauseDistinctB_openAtoms : ∀ (e : Expr) (ps : List (Atom × Atom)),
    (e.openAtoms ps).clauseDistinctB = e.clauseDistinctB
  | .val _, _ => rfl
  | .app _ _ _, _ => rfl
  | .datacon _ _ _, _ => rfl
  | .letE x t e₁ e₂, ps => by
    simp only [Expr.openAtoms, Expr.clauseDistinctB, Expr.clauseDistinctB_openAtoms e₁,
      Expr.clauseDistinctB_openAtoms e₂]
  | .letloc l le e, ps => by
    simp only [Expr.openAtoms, Expr.clauseDistinctB]; exact Expr.clauseDistinctB_openAtoms e _
  | .letregion R τ e, ps => by
    simp only [Expr.openAtoms, Expr.clauseDistinctB]; exact Expr.clauseDistinctB_openAtoms e _
  | .case v pats, ps => by
    simp only [Expr.openAtoms, Expr.clauseDistinctB]; exact Pat.listClauseDistinctB_openAtoms pats ps
theorem Pat.listClauseDistinctB_openAtoms : ∀ (pats : List Pat) (ps : List (Atom × Atom)),
    Pat.listClauseDistinctB (Pat.listOpenAtoms ps pats) = Pat.listClauseDistinctB pats
  | [], _ => rfl
  | .mk K bs e :: pats, ps => by
    simp only [Pat.listOpenAtoms, Pat.openAtoms, Pat.listClauseDistinctB, Pat.clauseDistinctB,
      Expr.clauseDistinctB_openAtoms e, Pat.listClauseDistinctB_openAtoms pats ps]
end

/-- Simultaneous atom opening keeps clause-distinctness (both ways). -/
theorem Expr.clauseDistinct_openAtoms {e : Expr} {ps : List (Atom × Atom)} :
    (e.openAtoms ps).ClauseDistinct ↔ e.ClauseDistinct := by
  unfold Expr.ClauseDistinct; rw [Expr.clauseDistinctB_openAtoms]

theorem Expr.clauseDistinct_openAtom {e : Expr} {L Lf : Atom} :
    (e.openAtom L Lf).ClauseDistinct ↔ e.ClauseDistinct := Expr.clauseDistinct_openAtoms

mutual
theorem Expr.clauseDistinctB_openRegion (R Rf : Region) : ∀ e : Expr,
    (e.openRegion R Rf).clauseDistinctB = e.clauseDistinctB
  | .val _ => rfl
  | .app _ _ _ => rfl
  | .datacon _ _ _ => rfl
  | .letE x t e₁ e₂ => by
    simp only [Expr.openRegion, Expr.clauseDistinctB, Expr.clauseDistinctB_openRegion R Rf e₁,
      Expr.clauseDistinctB_openRegion R Rf e₂]
  | .letloc l le e => by
    simp only [Expr.openRegion, Expr.clauseDistinctB]; exact Expr.clauseDistinctB_openRegion R Rf e
  | .letregion R' τ e => by
    simp only [Expr.openRegion, Expr.clauseDistinctB]
    split_ifs
    · rfl
    · exact Expr.clauseDistinctB_openRegion R Rf e
  | .case v pats => by
    simp only [Expr.openRegion, Expr.clauseDistinctB]; exact Pat.listClauseDistinctB_openRegion R Rf pats
theorem Pat.listClauseDistinctB_openRegion (R Rf : Region) : ∀ pats : List Pat,
    Pat.listClauseDistinctB (Pat.listOpenRegion R Rf pats) = Pat.listClauseDistinctB pats
  | [] => rfl
  | .mk K bs e :: pats => by
    simp only [Pat.listOpenRegion, Pat.openRegion, Pat.listClauseDistinctB, Pat.clauseDistinctB,
      Expr.clauseDistinctB_openRegion R Rf e, Pat.listClauseDistinctB_openRegion R Rf pats, List.map_map,
      Function.comp_def, LTy.mapLoc, RegRen.loc]
end

/-- Region opening keeps clause-distinctness (both ways). -/
theorem Expr.clauseDistinct_openRegion {e : Expr} {R Rf : Region} :
    (e.openRegion R Rf).ClauseDistinct ↔ e.ClauseDistinct := by
  unfold Expr.ClauseDistinct; rw [Expr.clauseDistinctB_openRegion]

/-- The subject of the plain D-Case contraction's substitution, the opened
branch, is clause-distinct: def:value-subst's definedness holds. -/
theorem BStep.case_subject_clauseDistinct {whole : Expr} {Θ : Theta} {S : Store} {M : MEnv} {ls : Loc}
    {pats : List Pat} {Θ' : Theta} {S' : Store} {M' : MEnv} {r' : Expr}
    (B : BStep DD FD whole Θ S M (.case (.locval ls) pats) Θ' S' M' r') :
    ∃ (K : Con) (bs : List (Var × LTy)) (eκ : Expr) (κ : ℕ) (Lfs : List Atom),
      pats[κ]? = some (.mk K bs eκ) ∧ (bs.map (·.1)).Nodup ∧
        (eκ.openAtoms ((bs.map (·.2.loc.atom)).zip Lfs)).ClauseDistinct := by
  cases B with
  | case ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs hc hread hK hpat huniq hn hbty hm hp hd₀ hcj fac hd
      hf₀ self hLfs hLnd hfresh hpos hxnd hand hcd hnc hred =>
    exact ⟨K, bs, eκ, κ, Lfs, hpat, hxnd, Expr.clauseDistinct_openAtoms.2 hcd⟩

/-- The same for the clash D-Case contraction. -/
theorem FStep.case_subject_clauseDistinct {whole : Expr} {Θ : Theta} {S : Store} {M : MEnv} {ls : Loc}
    {pats : List Pat} {Θ' : Theta} {S' : Store} {M' : MEnv} {r' : Expr}
    (F : FStep DD FD whole Θ S M (.case (.locval ls) pats) Θ' S' M' r') :
    ∃ (K : Con) (bs : List (Var × LTy)) (eκ : Expr) (κ : ℕ) (Lfs : List Atom),
      pats[κ]? = some (.mk K bs eκ) ∧ (bs.map (·.1)).Nodup ∧
        (eκ.openAtoms ((bs.map (·.2.loc.atom)).zip Lfs)).ClauseDistinct := by
  cases F with
  | case ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs e₀ s rest hc hread hK hpat huniq hn hbty hm hp
      hd₀ hcj fac hd hf₀ self hLfs hLnd hfresh hpos hxnd hand hcd hclash hs hsL hfr =>
    exact ⟨K, bs, eκ, κ, Lfs, hpat, hxnd, Expr.clauseDistinct_openAtoms.2 hcd⟩

/-- D-Case, D-LetLoc-Advance-Field and D-LetLoc-After read the store only
at a write-once store. -/
theorem BStep.case_writeOnce {whole : Expr} {Θ : Theta} {S : Store} {M : MEnv} {ls : Loc} {pats : List Pat}
    {Θ' : Theta} {S' : Store} {M' : MEnv} {r' : Expr}
    (B : BStep DD FD whole Θ S M (.case (.locval ls) pats) Θ' S' M' r') : WriteOnce S := by
  cases B with
  | case ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs hc hread hK hpat huniq hn hbty hm hp hd₀ hcj fac hd
      hf₀ self hLfs hLnd hfresh hpos hxnd hand hcd hnc hred hwo => exact hwo

theorem FStep.case_writeOnce {whole : Expr} {Θ : Theta} {S : Store} {M : MEnv} {ls : Loc} {pats : List Pat}
    {Θ' : Theta} {S' : Store} {M' : MEnv} {r' : Expr}
    (F : FStep DD FD whole Θ S M (.case (.locval ls) pats) Θ' S' M' r') : WriteOnce S := by
  cases F with
  | case ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs e₀ s rest hc hread hK hpat huniq hn hbty hm hp
      hd₀ hcj fac hd hf₀ self hLfs hLnd hfresh hpos hxnd hand hcd hclash hs hsL hfr hwo => exact hwo

theorem BStep.letLocField_writeOnce {whole : Expr} {Θ : Theta} {S : Store} {M : MEnv} {l : Loc} {l' : Loc}
    {K : Con} {j : ℕ} {t : LTy} {e : Expr} {Θ' : Theta} {S' : Store} {M' : MEnv} {r' : Expr}
    (B : BStep DD FD whole Θ S M (.letloc l (.advField l' K j t) e) Θ' S' M' r') : WriteOnce S := by
  cases B with
  | letLocField L L' L₀ ρ K j τ' e Lf c cK g hc hcK D hfresh hred hwo => exact hwo

theorem BStep.letLocAfter_writeOnce {whole : Expr} {Θ : Theta} {S : Store} {M : MEnv} {l : Loc} {t : LTy}
    {e : Expr} {Θ' : Theta} {S' : Store} {M' : MEnv} {r' : Expr}
    (B : BStep DD FD whole Θ S M (.letloc l (.after t) e) Θ' S' M' r') : WriteOnce S := by
  cases B with
  | letLocAfter L L' ρ τ' e Lf c c' hc D hfresh hred hwo => exact hwo

end SoCal
