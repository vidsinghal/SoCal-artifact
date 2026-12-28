/-
lem:function-result-root-pending (Pending occupancy at a function result
root), by one invariant: at the result root `p₀ = R.ε`, with `L` the result
atom (which no binder of the subject binds), "some location stands pending at
`p₀`, or some consumable location at `p₀` is not on `L`" is kept by every rule.
A T-LetLoc-After node at `p₀` whose input holds nothing pending at `p₀` creates
such a witness (its own bound location), and a derivation ending with nothing
pending at `p₀` and only `L^{R}` consumable there cannot contain one.
-/
import SoCal.Results.PendingOut
import SoCal.Results.SubstLoc
import SoCal.Results.SubstFresh

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- Some location stands pending at `p₀`, or consumable at `p₀` on an atom other
than `L`. -/
def RootWit (p₀ : Pos) (L : Atom) (N U : LocSet) : Prop :=
  ∃ l : Loc, l.pos = p₀ ∧ (l ∈ N ∨ (l ∈ U ∧ l.atom ≠ L))

/-- `L^{p₀}` is not re-added where the subject does not bind `L`. -/
theorem HasType.notPending_out {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete)
    {L : Atom} (hL : L ∉ J.e.atomBinders.map Prod.fst) {p₀ : Pos} (h : (⟨L, p₀⟩ : Loc) ∉ J.N) :
    (⟨L, p₀⟩ : Loc) ∉ J.N' := fun h' =>
  (D.pendingCensus hcc _ h').elim h hL

/-- The witness is kept along a clause-complete derivation that does not bind
`L`, when `L^{p₀}` is not pending. -/
theorem HasType.rootWit {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete)
    {p₀ : Pos} (hp₀ : p₀.path = []) {L : Atom} (hL : L ∉ J.e.atomBinders.map Prod.fst)
    (hNL : (⟨L, p₀⟩ : Loc) ∉ J.N) (hW : RootWit p₀ L J.N J.U) : RootWit p₀ L J.N' J.U' := by
  refine HasType.rec
    (motive_1 := fun Θ J D => D.ClauseComplete → L ∉ J.e.atomBinders.map Prod.fst →
      (⟨L, p₀⟩ : Loc) ∉ J.N → RootWit p₀ L J.N J.U → RootWit p₀ L J.N' J.U')
    (motive_2 := fun Θ J D => D.ClauseComplete → L ∉ J.pat.atomBinders.map Prod.fst →
      (⟨L, p₀⟩ : Loc) ∉ J.N → RootWit p₀ L J.N J.U → RootWit p₀ L J.N' J.U')
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat
    D hcc hL hNL hW
  case tVar => intros; assumption
  case tLoc => intros; assumption
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc hL hNL hW
    simp only [Expr.atomBinders, List.map_append, List.mem_append, not_or] at hL
    exact ih₂ hcc.2 hL.2 (D₁.notPending_out hcc.1 hL.1 hNL) (ih₁ hcc.1 hL.1 hNL hW)
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc hL hNL hW
    obtain ⟨hne, -, hcl⟩ := hcc
    have h0 : 0 < pats.length := List.length_pos_of_ne_nil hne
    exact ihp ⟨0, h0⟩ (hcl _) (fun h => hL (Expr.case_bound (List.getElem_mem h0) h)) hNL hW
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' Lb R' τ e t hA hτ hfresh hN'' hres D ih hcc hL hNL hW
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons, not_or] at hL
    obtain ⟨l, hl, hw⟩ := hW
    refine ih hcc hL.2 ?_ ⟨l, hl, hw.imp Or.inl id⟩
    rintro (h | h)
    · exact hNL h
    · exact hL.1 (by simpa [Loc.root] using h.1)
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' Lb L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc hL hNL hW
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons, not_or] at hL
    obtain ⟨l, hl, hw⟩ := hW
    refine ih hcc hL.2 ?_ ⟨l, hl, hw.imp (fun h => ⟨Or.inl h, ?_⟩) id⟩
    · rintro ⟨h | h, -⟩
      · exact hNL h
      · exact hL.1 h.1
    · rintro ⟨-, -, κ, π', -, -, hp⟩
      have := congrArg List.length hp
      rw [hl, hp₀] at this; simp at this
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' Lb L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hcc hL hNL hW
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons, not_or] at hL
    obtain ⟨l, hl, hw⟩ := hW
    refine ih hcc hL.2 ?_ ⟨l, hl, hw.imp Or.inl id⟩
    rintro (h | h)
    · exact hNL h
    · exact hL.1 (by simp at h; exact h.1)
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' Lb L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc hL hNL hW
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons, not_or] at hL
    obtain ⟨l, hl, hw⟩ := hW
    refine ih hcc hL.2 ?_ ⟨l, hl, hw.imp Or.inl id⟩
    rintro (h | h)
    · exact hNL h
    · exact hL.1 h.1
  case tData =>
    intro Θ Γ Sg C A N U K Ld ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hNd hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihf ihs hcc hL hNL hW
    by_cases hρ : ρ = p₀
    · subst hρ
      refine ⟨⟨Ld, ρ⟩, rfl, Or.inr ⟨Or.inr rfl, fun h => hNL (h ▸ hNd)⟩⟩
    · obtain ⟨l, hl, hw⟩ := hW
      refine ⟨l, hl, ?_⟩
      have hNr : ∀ (κ : Key) (π' : Path), l.pos.path ≠ ρ.path ++ κ :: π' := by
        intro κ π' h; have := congrArg List.length h; rw [hl, hp₀] at this; simp at this
      rcases hw with h | ⟨h, ha⟩
      · refine Or.inl ⟨⟨⟨h, fun h' => hρ ?_⟩, ?_⟩, ?_⟩
        · rw [Set.mem_singleton_iff.1 h'] at hl; exact hl
        · rintro ⟨j, -, -, rfl⟩; exact hρ hl
        · rintro ⟨-, -, κ, π', -, -, hp⟩; exact hNr κ π' hp
      · refine Or.inr ⟨Or.inl ⟨⟨h, ?_⟩, ?_⟩, ha⟩
        · rintro ⟨j, -, -, rfl⟩
          have := congrArg (fun p : Pos => p.path.length) hl
          simp [Pos.child, hp₀] at this
        · rintro ⟨t, -, rfl⟩; exact hρ hl
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink
      hA hlinks hsrcs hothers Dargs ih hcc hL hNL hW
    obtain ⟨l, hl, hw⟩ := hW
    by_cases hf : l ∈ {l : Loc | l.atom = lout.atom ∧ ∃ π'', PathOf DD ts.res.ty π'' ∧
        l.pos = lout.pos.extend π''}
    · rcases hw with h | ⟨h, ha⟩
      · obtain ⟨hat, π'', -, hp⟩ := hf
        have hπ : π'' = [] := by
          have := congrArg (fun p : Pos => p.path.length) hp
          simp [Pos.extend, hl, hp₀] at this; exact List.eq_nil_of_length_eq_zero (by omega)
        subst hπ
        have hlo : l = lout := by
          obtain ⟨la, lp⟩ := l; obtain ⟨oa, op⟩ := lout
          simp only [Pos.extend, List.append_nil] at hat hp; subst hat; subst hp; rfl
        subst hlo
        exact ⟨l, hl, Or.inr ⟨Or.inr rfl, fun ha => hNL (by rw [← hl, ← ha]; exact h)⟩⟩
      · exact ⟨l, hl, Or.inr ⟨Or.inl h, ha⟩⟩
    · exact ⟨l, hl, hw.imp (fun h => ⟨h, hf⟩) (fun ⟨h, ha⟩ => ⟨Or.inl h, ha⟩)⟩
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R' τ e t hdom hfresh D hne hNR hUR ih hcc hL hNL hW
    -- the witness stands in `N` or `U`, off the fresh region `R'`; so does the body's
    obtain ⟨l₀, hl₀, hw₀⟩ := hW
    have hp : p₀.region ≠ R' := by
      rcases hw₀ with h | ⟨h, -⟩
      · exact fun e => hfresh.2.2.2.2.1 ⟨l₀, h, hl₀ ▸ e⟩
      · exact fun e => hfresh.2.2.2.2.2 ⟨l₀, h, hl₀ ▸ e⟩
    obtain ⟨l, hl, hw⟩ := ih hcc (by simpa [Expr.atomBinders] using hL) hNL ⟨l₀, hl₀, hw₀⟩
    exact ⟨l, hl, hw.imp id fun h => ⟨⟨h.1, hl ▸ hp⟩, h.2⟩⟩
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc hL hNL hW
    simp only [Pat.atomBinders, List.map_append, List.mem_append, not_or] at hL
    exact ih hcc hL.2 hNL hW

theorem HasType.afterRoot_val {J : Judg} (D : HasType DD FD Θ J) (hv : J.e.IsVal) (R : Region) :
    D.AfterRoot R := by
  cases D <;> simp_all [Expr.IsVal, HasType.AfterRoot]

/-- A clause-complete derivation not binding `L` nor `R` that violates
`AfterRoot R` ends with `L^{R.ε}` not pending and a witness at `R.ε`.
The hypothesis `R ∉ J.e.boundRegions` is needed. Without
it the statement is false: under `letregion R`, a
T-LetLoc-After at `R.ε` with nothing pending there violates `AfterRoot R`, and
its witness (a consumable location at `R.ε`) is masked at T-LetRegion's
conclusion. -/
theorem HasType.rootWit_of_not_afterRoot {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete)
    {R : Region} {L : Atom} (hL : L ∉ J.e.atomBinders.map Prod.fst) (hRb : R ∉ J.e.boundRegions)
    (hna : ¬ D.AfterRoot R) :
    (⟨L, ⟨R, []⟩⟩ : Loc) ∉ J.N' ∧ RootWit ⟨R, []⟩ L J.N' J.U' := by
  refine HasType.rec
    (motive_1 := fun Θ J D => D.ClauseComplete → L ∉ J.e.atomBinders.map Prod.fst →
      R ∉ J.e.boundRegions →
      ¬ D.AfterRoot R → (⟨L, ⟨R, []⟩⟩ : Loc) ∉ J.N' ∧ RootWit ⟨R, []⟩ L J.N' J.U')
    (motive_2 := fun Θ J D => D.ClauseComplete → L ∉ J.pat.atomBinders.map Prod.fst →
      R ∉ J.pat.regionBinders.map Prod.fst →
      ¬ D.AfterRoot R → (⟨L, ⟨R, []⟩⟩ : Loc) ∉ J.N' ∧ RootWit ⟨R, []⟩ L J.N' J.U')
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat
    D hcc hL hRb hna
  case tVar => intros; simp_all [HasType.AfterRoot]
  case tLoc => intros; simp_all [HasType.AfterRoot]
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc hL hRb hna
    simp only [Expr.atomBinders, List.map_append, List.mem_append, not_or] at hL
    simp only [HasType.AfterRoot, not_and_or] at hna
    simp only [Expr.boundRegions, Expr.regionBinders, List.map_append, List.mem_append, not_or] at hRb
    by_cases h₁ : D₁.AfterRoot R
    · exact ih₂ hcc.2 hL.2 hRb.2 (hna.resolve_left (not_not.2 h₁))
    · obtain ⟨hNL, hw⟩ := ih₁ hcc.1 hL.1 hRb.1 h₁
      exact ⟨D₂.notPending_out hcc.2 hL.2 hNL, D₂.rootWit hcc.2 rfl hL.2 hNL hw⟩
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc hL hRb hna
    obtain ⟨-, -, hcl⟩ := hcc
    simp only [HasType.AfterRoot, not_and_or, not_forall] at hna
    rcases hna with h | ⟨i, h⟩
    · exact absurd (Dv.afterRoot_val trivial R) h
    · exact ihp i (hcl i) (fun h' => hL (Expr.case_bound (List.getElem_mem i.2) h'))
        (fun h' => hRb (by
          simp only [Expr.boundRegions, Expr.regionBinders, List.mem_map] at h' ⊢
          obtain ⟨x, hx, rfl⟩ := h'
          exact ⟨x, Pat.mem_listRegionBinders.2 ⟨_, List.getElem_mem i.2, hx⟩, rfl⟩)) h
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' Lb R' τ e t hA hτ hfresh hN'' hres D ih hcc hL hRb hna
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons, not_or] at hL
    exact ih hcc hL.2 (by simpa [Expr.boundRegions, Expr.regionBinders] using hRb) hna
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' Lb L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc hL hRb hna
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons, not_or] at hL
    exact ih hcc hL.2 (by simpa [Expr.boundRegions, Expr.regionBinders] using hRb) hna
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' Lb L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hcc hL hRb hna
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons, not_or] at hL
    exact ih hcc hL.2 (by simpa [Expr.boundRegions, Expr.regionBinders] using hRb) hna
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' Lb L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc hL hRb hna
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons, not_or] at hL
    simp only [HasType.AfterRoot, not_and_or] at hna
    by_cases hnode : ρ.region = R → ρ.path = [] → ∃ Lx, (⟨Lx, ρ⟩ : Loc) ∈ N
    · exact ih hcc hL.2 (by simpa [Expr.boundRegions, Expr.regionBinders] using hRb)
        (hna.resolve_left (not_not.2 hnode))
    · simp only [not_imp, not_exists] at hnode
      obtain ⟨hreg, hpath, hnone⟩ := hnode
      have hρ : ρ = ⟨R, []⟩ := by obtain ⟨r, p⟩ := ρ; simp only at hreg hpath; subst hreg hpath; rfl
      subst hρ
      have hNL : (⟨L, ⟨R, []⟩⟩ : Loc) ∉ N ∪ {l | l.atom = Lb ∧ l.pos.region = R ∧
          InDesc DD Θ R [] l.pos.path} := by
        rintro (h | h)
        · exact hnone L h
        · exact hL.1 h.1
      have hw : RootWit ⟨R, []⟩ L (N ∪ {l | l.atom = Lb ∧ l.pos.region = R ∧
          InDesc DD Θ R [] l.pos.path}) U :=
        ⟨⟨Lb, ⟨R, []⟩⟩, rfl, Or.inl (Or.inr ⟨rfl, rfl, τR, τ', [], hR, hτ', .nil _, rfl⟩)⟩
      exact ⟨D.notPending_out hcc hL.2 hNL, D.rootWit hcc rfl hL.2 hNL hw⟩
  case tData =>
    intro Θ Γ Sg C A N U K Ld ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hNd hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihf ihs hcc hL hRb hna
    exact absurd ⟨fun j => (Dfac j).afterRoot_val trivial R,
      fun t => (Dself t).afterRoot_val trivial R⟩ hna
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink
      hA hlinks hsrcs hothers Dargs ih hcc hL hRb hna
    exact absurd (fun i => (Dargs i).afterRoot_val trivial R) hna
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R' τ e t hdom hfresh D hne hNR hUR ih hcc hL hRb hna
    -- `R` is not the bound region, so the body's witness survives the masking
    have hRR : R ≠ R' := fun e => hRb (by simp [Expr.boundRegions, Expr.regionBinders, e])
    obtain ⟨h₁, l, hl, hw⟩ := ih hcc (by simpa [Expr.atomBinders] using hL)
      (fun h => hRb (by
        simp only [Expr.boundRegions, Expr.regionBinders, List.map_cons, List.mem_cons] at h ⊢
        exact Or.inr h)) hna
    exact ⟨h₁, l, hl, hw.imp id fun h => ⟨⟨h.1, by rw [hl]; exact hRR⟩, h.2⟩⟩
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc hL hRb hna
    simp only [Pat.atomBinders, List.map_append, List.mem_append, not_or] at hL
    exact ih hcc hL.2 (by simpa [Pat.regionBinders, Expr.boundRegions] using hRb) hna

/-- A region the input allocation environment keys is bound by no `letregion`
of the subject (T-LetRegion's freshness, keys preserved along the derivation). -/
theorem HasType.keyed_not_bound {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) :
    ∀ R, (J.A R).isSome → R ∉ J.e.boundRegions := by
  have setKey : ∀ {A : AEnv} {R R₀ : Region} {s : AState}, (A R).isSome → (A.set R₀ s R).isSome := by
    intro A R R₀ s h
    by_cases e : R = R₀
    · subst e; simp [AEnv.set]
    · simp only [AEnv.set, Function.update_of_ne e]; exact h
  refine HasType.rec
    (motive_1 := fun Θ J D => D.ClauseComplete → ∀ R, (J.A R).isSome → R ∉ J.e.boundRegions)
    (motive_2 := fun Θ J D => D.ClauseComplete → ∀ R, (J.A R).isSome →
      R ∉ J.pat.regionBinders.map Prod.fst)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hcc
  case tVar => intros; simp [Expr.boundRegions, Expr.regionBinders]
  case tLoc => intros; simp [Expr.boundRegions, Expr.regionBinders]
  case tData => intros; simp [Expr.boundRegions, Expr.regionBinders]
  case tApp => intros; simp [Expr.boundRegions, Expr.regionBinders]
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc R hR h
    simp only [Expr.boundRegions, Expr.regionBinders, List.map_append, List.mem_append] at h
    rcases h with h | h
    · exact ih₁ hcc.1 R hR h
    · have hR' : (A' R).isSome := by
        have := D₁.aenv_regions_eq hcc.1
        have h' : R ∈ AEnv.regions A' := by rw [this]; exact hR
        exact h'
      exact ih₂ hcc.2 R hR' h
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc R hR h
    obtain ⟨-, -, hcl⟩ := hcc
    simp only [Expr.boundRegions, Expr.regionBinders, List.mem_map] at h
    obtain ⟨x, hx, rfl⟩ := h
    obtain ⟨p, hp, hxp⟩ := Pat.mem_listRegionBinders.1 hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact ihp ⟨i, hi⟩ (hcl _) _ hR (List.mem_map_of_mem hxp)
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R₀ τ e t hA hτ hfresh hN'' hres D ih hcc R hR h
    refine ih hcc R ?_ (by simpa [Expr.boundRegions, Expr.regionBinders] using h)
    show (Function.update A R₀ _ R).isSome
    by_cases e : R = R₀
    · subst e; simp
    · rw [Function.update_of_ne e]; exact hR
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc R hR' h
    exact ih hcc R (setKey hR') (by simpa [Expr.boundRegions, Expr.regionBinders] using h)
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hcc R hR' h
    exact ih hcc R (setKey hR') (by simpa [Expr.boundRegions, Expr.regionBinders] using h)
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc R hR' h
    exact ih hcc R (setKey hR') (by simpa [Expr.boundRegions, Expr.regionBinders] using h)
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R₀ τ e t hdom hfresh D hne hNR hUR ih hcc R hR h
    simp only [Expr.boundRegions, Expr.regionBinders, List.map_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact hfresh.2.2.2.1 hR
    · refine ih hcc R ?_ h
      show (Function.update A R₀ _ R).isSome
      by_cases e : R = R₀
      · subst e; simp
      · rw [Function.update_of_ne e]; exact hR
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc R hR h
    exact ih hcc R hR (by simpa [Pat.regionBinders, Expr.boundRegions] using h)

/-- A clause-complete derivation not binding `L` nor `R`, ending with nothing
pending at `R.ε` and only locations on `L` consumable there, satisfies
`AfterRoot R`: every T-LetLoc-After node at `R.ε` has a pending location there in
its input. The hypothesis `R ∉ J.e.boundRegions` is needed
(see `rootWit_of_not_afterRoot`). -/
theorem HasType.afterRoot_of_out {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete)
    {R : Region} {L : Atom} (hL : L ∉ J.e.atomBinders.map Prod.fst) (hRb : R ∉ J.e.boundRegions)
    (hN' : ∀ l ∈ J.N', l.pos ≠ ⟨R, []⟩) (hU' : ∀ l ∈ J.U', l.pos = ⟨R, []⟩ → l.atom = L) :
    D.AfterRoot R := by
  by_contra hna
  obtain ⟨-, l, hl, h | ⟨h, ha⟩⟩ := D.rootWit_of_not_afterRoot hcc hL hRb hna
  · exact hN' l h hl
  · exact ha (hU' l h hl)

/-- Helper for lem:function-result-root-pending (the counted form is the
program-level one below). Let `⊢fun fd` hold at a clause-complete body derivation, and let the body
satisfy binder uniqueness and scope discipline as def:singlybound's declaration
scope reads it at a body: its atom binders pairwise distinct, and none of them
the scheme's result atom. Then every T-LetLoc-After node of the body derivation
standing at the result root `R.ε` has some location `L_x^{R}` in its own input
pending-location set (`HasType.AfterRoot`). `⊢wfdecl` is not needed
(stronger). -/
theorem function_result_root_pending_body {fd : FunDecl} {N' U' : LocSet}
    {hshape : fd.scheme.Shaped fd.params.length}
    {hatoms : (fd.scheme.quant.map Prod.fst).Nodup} {hvars : fd.params.Nodup}
    {D : HasType DD FD Θ ⟨paramEnv fd.params fd.scheme.args,
        {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2},
        fun _ => none,
        bootA DD Θ fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom,
        rootFamily DD Θ fd.scheme.res.loc.atom fd.scheme.res.loc.pos.region, ∅,
        bootA DD Θ fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom, N', U',
        fd.body, fd.scheme.res⟩}
    {hdisch : rootFamily DD Θ fd.scheme.res.loc.atom fd.scheme.res.loc.pos.region ∩ N' = ∅}
    {hU : U' = {fd.scheme.res.loc}}
    {hR : ∃ τR, Θ fd.scheme.res.loc.pos.region = some τR}
    (hcc : (FunOk.tFun fd N' U' hshape hatoms hvars D hdisch hU hR).BodyCC)
    (hnd : (fd.body.atomBinders.map Prod.fst).Nodup)
    (hL : fd.scheme.res.loc.atom ∉ fd.body.atomBinders.map Prod.fst) :
    D.AfterRoot fd.scheme.res.loc.pos.region := by
  have hN' : N' = ∅ := funBody_pending_empty (hdisch := hdisch) (hU := hU) hcc hnd
  -- the result region is keyed by the body's input, so no binder of the body binds it
  have hRb : fd.scheme.res.loc.pos.region ∉ fd.body.boundRegions :=
    D.keyed_not_bound hcc _ (by simp [bootA])
  refine D.afterRoot_of_out hcc (L := fd.scheme.res.loc.atom) hL hRb
    (fun l hl => by rw [hN'] at hl; exact hl.elim) ?_
  intro l hl _
  rw [hU, Set.mem_singleton_iff] at hl
  rw [hl]

/-- lem:function-result-root-pending: the program (main
expression `whole` against its declarations `FD` and bootstrap `L_m^{R_m}`)
satisfies global binder uniqueness and scope discipline, and the body facts are
read off its declaration-scope clause for `f`'s declaration `FD[i]`. The
body derivation is clause-complete (`BodyCC`). `⊢wfdecl` is unused and dropped
(stronger). -/
theorem lem_function_result_root_pending {whole : Expr} {Lm : Atom} {Rm : Region}
    (hsb : SinglyBound whole FD Lm Rm) {i : ℕ} (hi : i < FD.length) {N' U' : LocSet}
    {hshape : FD[i].scheme.Shaped FD[i].params.length}
    {hatoms : (FD[i].scheme.quant.map Prod.fst).Nodup} {hvars : FD[i].params.Nodup}
    {D : HasType DD FD Θ ⟨paramEnv FD[i].params FD[i].scheme.args,
        {l | ∃ q ∈ FD[i].scheme.quant.take FD[i].params.length, l = Loc.root q.1 q.2},
        fun _ => none,
        bootA DD Θ FD[i].scheme.res.loc.pos.region FD[i].scheme.res.loc.atom,
        rootFamily DD Θ FD[i].scheme.res.loc.atom FD[i].scheme.res.loc.pos.region, ∅,
        bootA DD Θ FD[i].scheme.res.loc.pos.region FD[i].scheme.res.loc.atom, N', U',
        FD[i].body, FD[i].scheme.res⟩}
    {hdisch : rootFamily DD Θ FD[i].scheme.res.loc.atom FD[i].scheme.res.loc.pos.region ∩ N' = ∅}
    {hU : U' = {FD[i].scheme.res.loc}}
    {hR : ∃ τR, Θ FD[i].scheme.res.loc.pos.region = some τR}
    (hcc : (FunOk.tFun FD[i] N' U' hshape hatoms hvars D hdisch hU hR).BodyCC) :
    D.AfterRoot FD[i].scheme.res.loc.pos.region := by
  obtain ⟨hbin, -, -⟩ := funBody_subst_fresh_hyps (DD := DD) (Θ := Θ) hsb hi hshape
  exact function_result_root_pending_body hcc (scopeA_of_singlyBound hsb hi).1
    (fun h => (hbin _ h).2.2.2 rfl)

end SoCal
