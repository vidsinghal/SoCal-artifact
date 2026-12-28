/-
A well-typed redex has no clash (def `Clash`, SoCal/Guards): no binder of the
subject of a value substitution bears a name of a substituted value.

* The substituted values are location values: a value typed at the empty
  variable environment is not a variable.
* A typing derivation's subject binds no atom of a location of `Σ`
  (T-LetLoc-* and T-Pattern ask the bound atom fresh for `Σ`, and `Σ` only
  grows towards the leaves), and no region `Θ` keys (T-LetRegion asks
  `R ∉ dom Θ`, and `Θ` only grows towards the leaves):
  `HasType.binders_fresh`.
* D-Let-Val substitutes a value whose location is in `Σ` at a region `Θ` keys
  (T-Concrete-Loc): `HasType.noClash_letVal`.
* D-Case substitutes locations on fresh atoms at the scrutinee's region, which
  `Θ` keys: `noClash_caseVals`, `HasType.case_region_fresh`.

Opening changes no binder, so it neither creates nor removes a clash
(`Clash.openAtoms_iff`).
-/
import SoCal.Results.OpenSyntax
import SoCal.Results.ClauseDistinct
import SoCal.WholeTerm

namespace SoCal

variable {DD : Decls} {FD : List FunDecl}

mutual
theorem Expr.bvars_openAtoms : ∀ (e : Expr) (ps : List (Atom × Atom)), (e.openAtoms ps).bvars = e.bvars
  | .val _, _ => rfl
  | .app _ _ _, _ => rfl
  | .datacon _ _ _, _ => rfl
  | .letE x t e₁ e₂, ps => by
    simp only [Expr.openAtoms, Expr.bvars]; rw [Expr.bvars_openAtoms e₁, Expr.bvars_openAtoms e₂]
  | .letloc _ _ e, ps => by simp only [Expr.openAtoms, Expr.bvars]; exact Expr.bvars_openAtoms e _
  | .letregion _ _ e, ps => by simp only [Expr.openAtoms, Expr.bvars]; exact Expr.bvars_openAtoms e ps
  | .case _ pats, ps => by simp only [Expr.openAtoms, Expr.bvars]; exact Pat.listBvars_openAtoms pats ps
theorem Pat.listBvars_openAtoms : ∀ (pats : List Pat) (ps : List (Atom × Atom)),
    Pat.listBvars (Pat.listOpenAtoms ps pats) = Pat.listBvars pats
  | [], _ => rfl
  | .mk K bs e :: pats, ps => by
    simp only [Pat.listOpenAtoms, Pat.openAtoms, Pat.listBvars, Pat.bvars]
    rw [Expr.bvars_openAtoms e, Pat.listBvars_openAtoms pats ps]
end

/-- Opening changes no binder: the opened term clashes exactly when the term
does. -/
theorem Clash.openAtoms_iff {vs : List Val} {e : Expr} {ps : List (Atom × Atom)} :
    Clash vs (e.openAtoms ps) ↔ Clash vs e := by
  unfold Clash
  rw [Expr.bvars_openAtoms, Expr.abFst_openAtoms, Expr.rb_openAtoms]

theorem Pat.mem_listAtomBinders_fst {a : Atom} : ∀ {ps : List Pat},
    a ∈ (Pat.listAtomBinders ps).map Prod.fst → ∃ p ∈ ps, a ∈ p.atomBinders.map Prod.fst
  | [], h => by simp [Pat.listAtomBinders] at h
  | p :: ps, h => by
    simp only [Pat.listAtomBinders, List.map_append, List.mem_append] at h
    rcases h with h | h
    · exact ⟨p, List.mem_cons_self, h⟩
    · obtain ⟨q, hq, h⟩ := Pat.mem_listAtomBinders_fst h
      exact ⟨q, List.mem_cons_of_mem _ hq, h⟩

theorem Pat.mem_listRegionBinders_fst {R : Region} : ∀ {ps : List Pat},
    R ∈ (Pat.listRegionBinders ps).map Prod.fst → ∃ p ∈ ps, R ∈ p.regionBinders.map Prod.fst
  | [], h => by simp [Pat.listRegionBinders] at h
  | p :: ps, h => by
    simp only [Pat.listRegionBinders, List.map_append, List.mem_append] at h
    rcases h with h | h
    · exact ⟨p, List.mem_cons_self, h⟩
    · obtain ⟨q, hq, h⟩ := Pat.mem_listRegionBinders_fst h
      exact ⟨q, List.mem_cons_of_mem _ hq, h⟩

/-- A typed subject binds no atom of a location of `Σ` and no region `Θ`
keys. -/
theorem HasType.binders_fresh {Θ : Theta} {J : Judg} (D : HasType DD FD Θ J) :
    (∀ l ∈ J.Sg, l.atom ∉ J.e.atomBinders.map Prod.fst) ∧
      ∀ R, (Θ R).isSome → R ∉ J.e.regionBinders.map Prod.fst := by
  refine HasType.rec
    (motive_1 := fun Θ J _ => (∀ l ∈ J.Sg, l.atom ∉ J.e.atomBinders.map Prod.fst) ∧
      ∀ R, (Θ R).isSome → R ∉ J.e.regionBinders.map Prod.fst)
    (motive_2 := fun Θ J _ => (∀ l ∈ J.Sg, l.atom ∉ J.pat.atomBinders.map Prod.fst) ∧
      ∀ R, (Θ R).isSome → R ∉ J.pat.regionBinders.map Prod.fst)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar =>
    intros; exact ⟨fun _ _ h => by simp [Expr.atomBinders] at h, fun _ _ h => by simp [Expr.regionBinders] at h⟩
  case tLoc =>
    intros; exact ⟨fun _ _ h => by simp [Expr.atomBinders] at h, fun _ _ h => by simp [Expr.regionBinders] at h⟩
  case tData =>
    intros; exact ⟨fun _ _ h => by simp [Expr.atomBinders] at h, fun _ _ h => by simp [Expr.regionBinders] at h⟩
  case tApp =>
    intros; exact ⟨fun _ _ h => by simp [Expr.atomBinders] at h, fun _ _ h => by simp [Expr.regionBinders] at h⟩
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂
    refine ⟨fun l' hl' h => ?_, fun R hR h => ?_⟩
    · simp only [Expr.atomBinders, List.map_append, List.mem_append] at h
      rcases h with h | h
      · exact ih₁.1 l' hl' h
      · exact ih₂.1 l' (Or.inl hl') h
    · simp only [Expr.regionBinders, List.map_append, List.mem_append] at h
      rcases h with h | h
      · exact ih₁.2 R hR h
      · exact ih₂.2 R hR h
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp
    refine ⟨fun l hl h => ?_, fun R hR h => ?_⟩
    · simp only [Expr.atomBinders] at h
      obtain ⟨p, hp, h⟩ := Pat.mem_listAtomBinders_fst h
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      exact (ihp ⟨i, hi⟩).1 l hl h
    · simp only [Expr.regionBinders] at h
      obtain ⟨p, hp, h⟩ := Pat.mem_listRegionBinders_fst h
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      exact (ihp ⟨i, hi⟩).2 R hR h
  case tStart =>
    intros; rename_i ih
    have hfresh := ‹AtomFreshEnvs _ _ _ _ _ _ _›
    refine ⟨fun l hl h => ?_, fun R' hR' h => ?_⟩
    · simp only [Expr.atomBinders, List.map_cons, List.mem_cons] at h
      rcases h with h | h
      · exact hfresh.2.1 ⟨l, hl, h⟩
      · exact ih.1 l hl h
    · simp only [Expr.regionBinders] at h; exact ih.2 R' hR' h
  case tAdvTags =>
    intros; rename_i ih
    have hfresh := ‹AtomFreshEnvs _ _ _ _ _ _ _›
    refine ⟨fun l hl h => ?_, fun R' hR' h => ?_⟩
    · simp only [Expr.atomBinders, List.map_cons, List.mem_cons] at h
      rcases h with h | h
      · exact hfresh.2.1 ⟨l, hl, h⟩
      · exact ih.1 l hl h
    · simp only [Expr.regionBinders] at h; exact ih.2 R' hR' h
  case tAdvField =>
    intros; rename_i ih
    have hfresh := ‹AtomFreshEnvs _ _ _ _ _ _ _›
    refine ⟨fun l hl h => ?_, fun R' hR' h => ?_⟩
    · simp only [Expr.atomBinders, List.map_cons, List.mem_cons] at h
      rcases h with h | h
      · exact hfresh.2.1 ⟨l, hl, h⟩
      · exact ih.1 l hl h
    · simp only [Expr.regionBinders] at h; exact ih.2 R' hR' h
  case tAfter =>
    intros; rename_i ih
    have hfresh := ‹AtomFreshEnvs _ _ _ _ _ _ _›
    refine ⟨fun l hl h => ?_, fun R' hR' h => ?_⟩
    · simp only [Expr.atomBinders, List.map_cons, List.mem_cons] at h
      rcases h with h | h
      · exact hfresh.2.1 ⟨l, hl, h⟩
      · exact ih.1 l hl h
    · simp only [Expr.regionBinders] at h; exact ih.2 R' hR' h
  case tRegion =>
    intros; rename_i R τ e t hdom hfresh D hne hNR hUR ih
    refine ⟨fun l hl h => ih.1 l hl (by simpa [Expr.atomBinders] using h), fun R' hR' h => ?_⟩
    simp only [Expr.regionBinders, List.map_cons, List.mem_cons] at h
    rcases h with rfl | h
    · rw [hdom] at hR'; cases hR'
    · refine ih.2 R' ?_ h
      rw [Function.update_apply]; split_ifs
      · rfl
      · exact hR'
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih
    refine ⟨fun l hl h => ?_, fun R hR h => ?_⟩
    · simp only [Pat.atomBinders, List.map_append, List.map_map, List.mem_append, List.mem_map,
        Function.comp] at h
      rcases h with ⟨b, hb, h⟩ | h
      · exact (hfresh b hb).2.1 ⟨l, hl, h.symm⟩
      · exact ih.1 l (Or.inl hl) (List.mem_map.2 h)
    · simp only [Pat.regionBinders] at h; exact ih.2 R hR h

/-- A typed subject clashes with no location values standing in `Σ` at regions
`Θ` keys. -/
theorem HasType.noClash {Θ : Theta} {J : Judg} (D : HasType DD FD Θ J) {vs : List Val}
    (hv : ∀ v ∈ vs, v.vars = [] ∧ ∀ l ∈ v.locs, l ∈ J.Sg ∧ (Θ l.pos.region).isSome) :
    ¬ Clash vs J.e := by
  rintro (⟨v, hv', x, hx, -⟩ | ⟨v, hv', l, hl, h⟩ | ⟨v, hv', l, hl, h⟩)
  · rw [(hv v hv').1] at hx; cases hx
  · exact D.binders_fresh.1 l ((hv v hv').2 l hl).1 h
  · exact D.binders_fresh.2 _ ((hv v hv').2 l hl).2 h

/-- D-Let-Val at a redex typed at the empty variable environment has no clash:
the value is a location in `Σ` at a region `Θ` keys, and the continuation is
typed with that location in `Σ`. -/
theorem HasType.noClash_letVal {Θ : Theta} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} {A' : AEnv} {N' U' : LocSet} {x : Var} {t : LTy} {v₁ : Val} {e₂ : Expr} {t' : LTy}
    (hΓ : ∀ y, Γ y = none)
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', .letE x t (.val v₁) e₂, t'⟩) :
    ¬ Clash [v₁] e₂ := by
  cases D with
  | tLet _ _ _ _ _ _ A₁ N₁ U₁ _ _ _ _ τ₁ l _ _ _ D₁ D₂ =>
    refine D₂.noClash fun v hv => ?_
    simp only [List.mem_singleton] at hv; subst hv
    cases D₁ with
    | tVar _ _ _ _ _ _ y τ τR l' hy _ _ _ => rw [hΓ] at hy; cases hy
    | tLoc _ _ _ _ _ _ τ τR l' hS hR hτ =>
      refine ⟨rfl, fun l'' hl'' => ?_⟩
      simp only [Val.locs, List.mem_singleton] at hl''; subst hl''
      exact ⟨Or.inr rfl, by simp [hR]⟩

/-- D-Case's field locations clash with no binder of the selected branch when
their fresh atoms are bound nowhere in it and the scrutinee's region is bound
by none of its `letregion`s. -/
theorem noClash_caseVals {eκ : Expr} {Lfs : List Atom} {ρs : Pos} {K : Con} {m n : ℕ}
    (ps : List (Atom × Atom)) (hn : n ≤ Lfs.length)
    (hat : ∀ a ∈ Lfs, a ∉ eκ.atomBinders.map Prod.fst)
    (hreg : ρs.region ∉ eκ.regionBinders.map Prod.fst) :
    ¬ Clash ((List.range n).map fun h => Val.locval ⟨Lfs.getD h ⟨0⟩, casePos ρs K m h⟩)
      (eκ.openAtoms ps) := by
  rw [Clash.openAtoms_iff]
  rintro (⟨v, hv, x, hx, -⟩ | ⟨v, hv, l, hl, h⟩ | ⟨v, hv, l, hl, h⟩) <;>
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hv
  · simp [Val.vars] at hx
  · simp only [Val.locs, List.mem_singleton] at hl; subst hl
    refine hat _ ?_ h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by have := List.mem_range.1 hk; omega)]
    exact List.getElem_mem _
  · simp only [Val.locs, List.mem_singleton] at hl; subst hl
    refine hreg ?_
    have hr : (casePos ρs K m k).region = ρs.region := by unfold casePos; split_ifs <;> rfl
    rwa [hr] at h

/-- T-Concrete-Loc, inverted at the region: a typed location value stands in
`Σ` at a region `Θ` keys. -/
theorem HasType.locval_keyed {Θ : Theta} {J : Judg} (D : HasType DD FD Θ J) {l : Loc}
    (h : J.e = .val (.locval l)) : l ∈ J.Sg ∧ (Θ l.pos.region).isSome := by
  cases D with
  | tLoc Γ Sg C A N U τ τR l' hS hR hτ =>
    simp only [Expr.val.injEq, Val.locval.injEq] at h
    subst h
    exact ⟨hS, by simp [hR]⟩
  | _ => simp_all

/-- At a typed `case`, the scrutinee's region is bound by no `letregion` of a
clause's branch: `Θ` keys it (T-Concrete-Loc) and the branch is typed at `Θ`. -/
theorem HasType.case_region_fresh {Θ : Theta} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} {A' : AEnv} {N' U' : LocSet} {ls : Loc} {pats : List Pat} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', .case (.locval ls) pats, t⟩)
    {κ : ℕ} {K : Con} {bs : List (Var × LTy)} {eκ : Expr} (hpat : pats[κ]? = some (.mk K bs eκ)) :
    ls.pos.region ∉ eκ.regionBinders.map Prod.fst := by
  cases D with
  | tCase _ _ _ _ _ _ _ _ _ _ τs'' ls' _ _ Dv hd hc Dpat =>
    obtain ⟨hκ, hpκ⟩ := List.getElem?_eq_some_iff.1 hpat
    have hθ : (Θ ls.pos.region).isSome := (Dv.locval_keyed rfl).2
    have hP := Dpat ⟨κ, hκ⟩
    simp only [Fin.getElem_fin, hpκ] at hP
    cases hP with
    | tPat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ τs hK hn hbind hfresh hLd hxd hres De =>
      exact De.binders_fresh.2 _ hθ

mutual
/-- An atom a term binds occurs in it. -/
theorem Expr.atomBinders_sub_atoms : ∀ (e : Expr) (a : Atom), a ∈ e.atomBinders.map Prod.fst → a ∈ e.atoms
  | .val _, _, h => by simp [Expr.atomBinders] at h
  | .app _ _ _, _, h => by simp [Expr.atomBinders] at h
  | .datacon _ _ _, _, h => by simp [Expr.atomBinders] at h
  | .letE x t e₁ e₂, a, h => by
    simp only [Expr.atomBinders, List.map_append, List.mem_append] at h
    simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append, List.mem_cons,
      List.mem_append]
    rcases h with h | h
    · exact Or.inr (Or.inl (Expr.atomBinders_sub_atoms e₁ a h))
    · exact Or.inr (Or.inr (Expr.atomBinders_sub_atoms e₂ a h))
  | .letloc l le e, a, h => by
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons] at h
    simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append, List.mem_cons,
      List.mem_append]
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Expr.atomBinders_sub_atoms e a h))
  | .letregion R τ e, a, h => by
    simp only [Expr.atomBinders] at h
    simp only [Expr.atoms, Expr.locs]
    exact Expr.atomBinders_sub_atoms e a h
  | .case v ps, a, h => by
    simp only [Expr.atomBinders] at h
    simp only [Expr.atoms, Expr.locs, locAtoms, List.map_append, List.mem_append]
    exact Or.inr (Pat.listAtomBinders_sub_atoms ps a h)
theorem Pat.listAtomBinders_sub_atoms : ∀ (ps : List Pat) (a : Atom),
    a ∈ (Pat.listAtomBinders ps).map Prod.fst → a ∈ (Pat.listLocs ps).map (·.atom)
  | [], _, h => by simp [Pat.listAtomBinders] at h
  | .mk K bs e :: ps, a, h => by
    simp only [Pat.listAtomBinders, Pat.atomBinders, List.map_append, List.map_map, List.mem_append] at h
    simp only [Pat.listLocs, Pat.locs, List.map_append, List.map_map, List.mem_append]
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl (by simpa [Function.comp_def] using h))
    · exact Or.inl (Or.inr (Expr.atomBinders_sub_atoms e a h))
    · exact Or.inr (Pat.listAtomBinders_sub_atoms ps a h)
end

/-- An atom a clause's branch binds occurs in the `case`. -/
theorem Pat.branch_binders_sub_case {v : Val} {pats : List Pat} {K : Con} {bs : List (Var × LTy)}
    {eκ : Expr} (hmem : Pat.mk K bs eκ ∈ pats) (a : Atom) (h : a ∈ eκ.atomBinders.map Prod.fst) :
    a ∈ (Expr.case v pats).atoms := by
  refine Expr.atomBinders_sub_atoms _ a ?_
  simp only [Expr.atomBinders]
  refine ((Pat.atomBinders_sublist_listAtomBinders hmem).map Prod.fst).subset ?_
  simp only [Pat.atomBinders, List.map_append, List.mem_append]
  exact Or.inr h

/-- A typed clause's branch binds no region `Θ` keys. -/
theorem PatType.branch_region_fresh {Θ : Theta} {J : PJudg} (P : PatType DD FD Θ J) {K : Con}
    {bs : List (Var × LTy)} {e : Expr} (hp : J.pat = .mk K bs e) {R : Region} (hR : (Θ R).isSome) :
    R ∉ e.regionBinders.map Prod.fst := by
  cases P with
  | tPat τs'' ls Γ Sg C A N U A' N' U' K' bs' e' t τs hK hn hbind hfresh hLd hxd hres De =>
    simp only [Pat.mk.injEq] at hp
    obtain ⟨-, -, rfl⟩ := hp
    exact De.binders_fresh.2 _ hR

theorem Expr.atoms_letE_split {x : Var} {t : LTy} {e₁ e₂ : Expr} {a : Atom}
    (h : a ∉ (Expr.letE x t e₁ e₂).atoms) : a ∉ e₁.atoms ∧ a ∉ e₂.atoms := by
  simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append, List.mem_cons,
    List.mem_append, not_or] at h
  exact ⟨h.2.1, h.2.2⟩

/-- The redex of a typed `E[r]` is typed at the same inputs: the hole of an
evaluation context sits under first premises of T-Let only. -/
theorem HasType.ctx_redex_env {Θ : Theta} {J : Judg} (D : HasType DD FD Θ J) (E : Ctx) (r : Expr)
    (he : J.e = E.fill r) : ∃ (A₁ : AEnv) (N₁ U₁ : LocSet) (t₁ : LTy),
      Nonempty (HasType DD FD Θ ⟨J.Γ, J.Sg, J.C, J.A, J.N, J.U, A₁, N₁, U₁, r, t₁⟩) := by
  induction E generalizing J with
  | hole =>
    obtain ⟨Γ, Sg, C, A, N, U, A', N', U', e, t⟩ := J
    simp only [Ctx.fill] at he; subst he
    exact ⟨_, _, _, _, ⟨D⟩⟩
  | letC x t E e₂ ih =>
    cases D with
    | tLet Γ Sg C A N U A' N' U' A'' N'' U'' x' τ₁ l e₁ e₂' t₂ D₁ D₂ =>
      simp only [Ctx.fill, Expr.letE.injEq] at he
      have h := ih D₁ he.2.2.1
      exact h
    | _ => simp [Ctx.fill] at he

/-- No clash contraction at a configuration typed at the empty variable
environment: D-Let-Val's and D-Case's subjects have no clash there. -/
theorem FStep.not_typed {Θ : Theta} {J : Judg} (D : HasType DD FD Θ J) (hΓ : ∀ y, J.Γ y = none)
    {E : Ctx} {r : Expr} (he : J.e = E.fill r) {S : Store} {M : MEnv} {Θ' : Theta} {S' : Store}
    {M' : MEnv} {r' : Expr} (B : FStep DD FD (E.fill r) Θ S M r Θ' S' M' r') : False := by
  obtain ⟨A₁, N₁, U₁, t₁, ⟨Dr⟩⟩ := D.ctx_redex_env E r he
  cases B with
  | letVal x t v₁ e₂ e₀ s rest hcd hclash hs hfr => exact Dr.noClash_letVal hΓ hclash
  | case ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs e₀ s rest hc hread hK hpat huniq hn hbty hm hp
      hd₀ hcj fac hd hf₀ self hLfs hLnd hfresh hpos hxnd hand hcd hclash hs hsL hfr =>
    refine noClash_caseVals _ hLfs.ge (fun a ha hb => ?_) (Dr.case_region_fresh hpat) hclash
    exact (hfresh a ha).2.1
      (Ctx.atoms_fill' E (Pat.branch_binders_sub_case (List.mem_of_getElem? hpat) a hb))

end SoCal
