/-
lem:preservation-ap, item rp:invariant's adequacy half (the text's paragraph
"Region typing environment"): `Θ` is adequate for the reduct's components and
term. Coverage and declaredness: every region the new scope's free components
name is one the old scope's name. The reduct's own adequacy (read
with its binders): the declaration body is adequate (adequacy's conjunct for
declaration bodies); Freshen renames its `letregion` binders to supply regions
outside `dom Θ` (`freshenE_adeq`); `σ` sends an annotation at a
substitution-domain region `R_i` to `R_i'.π_i'.π_a`, adequate by the equation
`typeAt(τ_{R_i'}, π_i') = τ_{R_i}` (lem:located-coherent at T-App's value or
result premise, with root agreement at the scheme) and path composition, and
fixes every location at a region the body binds (`Expr.adeq_locSubst`); the
arguments are adequate values (`Expr.adeq_substV`).
-/
import SoCal.Results.ApInvariant

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

mutual
/-- A term with no bare region has no `start` and no `letregion`. -/
theorem Expr.nil_of_bare : ∀ e : Expr, e.bareRegions = [] → e.starts = [] ∧ e.letregions = []
  | .val _, _ => ⟨rfl, rfl⟩
  | .app .., _ => ⟨rfl, rfl⟩
  | .datacon .., _ => ⟨rfl, rfl⟩
  | .letE _ _ e₁ e₂, h => by
    simp only [Expr.bareRegions, List.append_eq_nil_iff] at h
    obtain ⟨a₁, b₁⟩ := Expr.nil_of_bare e₁ h.1
    obtain ⟨a₂, b₂⟩ := Expr.nil_of_bare e₂ h.2
    simp [Expr.starts, Expr.letregions, a₁, a₂, b₁, b₂]
  | .letloc _ le e, h => by
    simp only [Expr.bareRegions, List.append_eq_nil_iff] at h
    obtain ⟨a, b⟩ := Expr.nil_of_bare e h.2
    refine ⟨?_, by simp [Expr.letregions, b]⟩
    cases le <;> simp_all [Expr.starts, LocExpr.starts, LocExpr.bareRegions]
  | .letregion _ _ _, h => by simp [Expr.bareRegions] at h
  | .case _ ps, h => by
    simp only [Expr.bareRegions] at h
    obtain ⟨a, b⟩ := Pat.nil_of_listBare ps h
    exact ⟨by simp [Expr.starts, a], by simp [Expr.letregions, b]⟩
theorem Pat.nil_of_listBare : ∀ ps : List Pat, Pat.listBareRegions ps = [] →
    Pat.listStarts ps = [] ∧ Pat.listLetregions ps = []
  | [], _ => ⟨rfl, rfl⟩
  | .mk _ _ e :: ps, h => by
    simp only [Pat.listBareRegions, Pat.bareRegions, List.append_eq_nil_iff] at h
    obtain ⟨a₁, b₁⟩ := Expr.nil_of_bare e h.1
    obtain ⟨a₂, b₂⟩ := Pat.nil_of_listBare ps h.2
    simp [Pat.listStarts, Pat.starts, Pat.listLetregions, Pat.letregions, a₁, a₂, b₁, b₂]
end

/-- Freshen keeps each annotation's type and position, where no `letregion`
moves a region: it renames atoms alone. -/
theorem freshenE_ltys : ∀ (e : Expr) (ρ : Ren) (s s' : Supply) (e' : Expr),
    freshenE ρ s e = some (e', s') → (∀ R, ρ.region R = R) → e.regionBinders = [] →
      ∀ t' ∈ e'.ltys, ∃ t ∈ e.ltys, t'.ty = t.ty ∧ t'.loc.pos = t.loc.pos := by
  intro e
  induction e using Expr.rec (motive_2 := fun p => ∀ (ρ : Ren) (s s' : Supply) (e' : Expr),
      freshenE ρ s p.body = some (e', s') → (∀ R, ρ.region R = R) → p.body.regionBinders = [] →
        ∀ t' ∈ e'.ltys, ∃ t ∈ p.body.ltys, t'.ty = t.ty ∧ t'.loc.pos = t.loc.pos)
    (motive_3 := fun ps => ∀ (ρ : Ren) (s s' : Supply) (ps' : List Pat),
      freshenPats ρ s ps = some (ps', s') → (∀ R, ρ.region R = R) → Pat.listRegionBinders ps = [] →
        ∀ t' ∈ Pat.listLtys ps', ∃ t ∈ Pat.listLtys ps, t'.ty = t.ty ∧ t'.loc.pos = t.loc.pos) with
  | val v => intro ρ s s' e' h _ _; obtain ⟨rfl, rfl⟩ := freshenE_val h; simp [Expr.ltys]
  | app f ls vs => intro ρ s s' e' h _ _; obtain ⟨rfl, rfl⟩ := freshenE_app h; simp [Expr.ltys]
  | datacon K l vs => intro ρ s s' e' h _ _; obtain ⟨rfl, rfl⟩ := freshenE_datacon h; simp [Expr.ltys]
  | letE x t e₁ e₂ ih₁ ih₂ =>
    intro ρ s s' e' h hreg hrb
    obtain ⟨x', s₁, e₁', s₂, e₂', h₁, h₂, h₃, rfl⟩ := freshenE_letE h
    simp only [Expr.regionBinders, List.append_eq_nil_iff] at hrb
    intro t' ht'
    simp only [Expr.ltys, List.mem_cons, List.mem_append] at ht' ⊢
    rcases ht' with rfl | ht' | ht'
    · exact ⟨t, Or.inl rfl, rfl, by simp [Ren.lty, Ren.loc, hreg]⟩
    · obtain ⟨t₀, h₀, e₁, e₂⟩ := ih₁ ρ s₁ s₂ e₁' h₂ hreg hrb.1 t' ht'
      exact ⟨t₀, Or.inr (Or.inl h₀), e₁, e₂⟩
    · obtain ⟨t₀, h₀, e₁, e₂⟩ := ih₂ _ s₂ s' e₂' h₃ hreg hrb.2 t' ht'
      exact ⟨t₀, Or.inr (Or.inr h₀), e₁, e₂⟩
  | letloc l le e ih =>
    intro ρ s s' e' h hreg hrb
    obtain ⟨a', s₁, e₁', h₁, h₂, rfl⟩ := freshenE_letloc h
    simp only [Expr.regionBinders] at hrb
    intro t' ht'
    simp only [Expr.ltys, List.mem_append] at ht' ⊢
    rcases ht' with ht' | ht'
    · simp only [Ren.locExpr, LocExpr.ltys_mapLocs', List.mem_map] at ht'
      obtain ⟨t₀, h₀, rfl⟩ := ht'
      exact ⟨t₀, Or.inl h₀, rfl, by simp [LTy.mapLoc, Ren.loc, hreg]⟩
    · obtain ⟨t₀, h₀, e₁, e₂⟩ := ih _ s₁ s' e₁' h₂ hreg hrb t' ht'
      exact ⟨t₀, Or.inr h₀, e₁, e₂⟩
  | letregion R τ e ih => intro ρ s s' e' _ _ hrb; simp [Expr.regionBinders] at hrb
  | case v ps ih =>
    intro ρ s s' e' h hreg hrb
    obtain ⟨ps', h₁, rfl⟩ := freshenE_case h
    simp only [Expr.regionBinders] at hrb
    simpa [Expr.ltys] using ih ρ s s' ps' h₁ hreg hrb
  | mk K bs e ih => rename_i ρ s s' e' h hreg hrb t' ht'; exact ih ρ s s' e' h hreg hrb t' ht'
  | nil =>
    rename_i ρ s s' ps' h _ _ t' ht'
    simp only [freshenPats, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp [Pat.listLtys] at ht'
  | cons p ps ihp ihps =>
    rename_i ρ s s' ps' h hreg hrb t' ht'
    obtain ⟨K, bs, e⟩ := p
    obtain ⟨names, s₁, e₁', s₂, ps₁, h₁, h₂, h₃, rfl⟩ := freshenPats_cons h
    simp only [Pat.listRegionBinders, Pat.regionBinders, List.append_eq_nil_iff] at hrb
    simp only [Pat.listLtys, Pat.ltys, List.mem_append] at ht' ⊢
    rcases ht' with (ht' | ht') | ht'
    · simp only [Ren.clauseBinders, List.map_map, List.mem_map, Function.comp_def] at ht'
      obtain ⟨⟨b, n⟩, hbn, rfl⟩ := ht'
      exact ⟨b.2, Or.inl (Or.inl (List.mem_map_of_mem (List.of_mem_zip hbn).1)), rfl,
        by simp [Ren.loc, hreg]⟩
    · obtain ⟨t₀, h₀, e₁, e₂⟩ := ihp _ s₁ s₂ e₁' h₂ hreg hrb.1 t' ht'
      exact ⟨t₀, Or.inl (Or.inr h₀), e₁, e₂⟩
    · obtain ⟨t₀, h₀, e₁, e₂⟩ := ihps ρ s₂ s' ps₁ h₃ hreg hrb.2 t' ht'
      exact ⟨t₀, Or.inr h₀, e₁, e₂⟩

/-- A target position is some root's target's. -/
theorem LocSubst.targetPos_some {σ : LocSubst} (hlen : σ.roots.length = σ.targets.length) {R : Region}
    {ρ' : Pos} (h : σ.targetPos R = some ρ') :
    ∃ k, ∃ hk : k < σ.roots.length, σ.roots[k].2 = R ∧ ρ' = (σ.targets[k]'(hlen ▸ hk)).pos := by
  simp only [LocSubst.targetPos, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, rfl⟩ := h
  have hmem := List.mem_of_find?_eq_some hx
  have hp : x.1.2 = R := by simpa using List.find?_some hx
  obtain ⟨k, hk, rfl⟩ := (LocSubst.mem_pairs_iff hlen).1 hmem
  exact ⟨k, hk, hp, rfl⟩

/-! ### Freshen keeps adequacy -/

theorem Supply.Rest.regions_sub {s' s : Supply} (h : s'.Rest s) : s'.regions ⊆ s.regions := by
  obtain ⟨-, ⟨k, hk⟩, -⟩ := h; rw [hk]; exact List.drop_subset _ _

theorem Supply.Rest.regions_nodup {s' s : Supply} (h : s'.Rest s) (hs : s.regions.Nodup) :
    s'.regions.Nodup := by
  obtain ⟨-, ⟨k, hk⟩, -⟩ := h; rw [hk]; exact hs.sublist (List.drop_sublist _ _)

section FreshenAdeq
variable {Θ₁ Θ₂ : Theta}

theorem LocAdeq.ren {ρ : Ren} {l : Loc} (h : Θ₂ (ρ.region l.pos.region) = Θ₁ l.pos.region)
    (ha : LocAdeq DD Θ₁ l) : LocAdeq DD Θ₂ (ρ.loc l) := by
  obtain ⟨τ, hτ, hd⟩ := ha; exact ⟨τ, by simp only [Ren.loc]; rw [h]; exact hτ, hd⟩

theorem LTyAdeq.ren {ρ : Ren} {t : LTy} (h : Θ₂ (ρ.region t.loc.pos.region) = Θ₁ t.loc.pos.region)
    (ha : LTyAdeq DD Θ₁ t) : LTyAdeq DD Θ₂ (ρ.lty t) := by
  obtain ⟨h₁, τR, hθ, hp, ht⟩ := ha
  exact ⟨LocAdeq.ren h h₁, τR, by simp only [Ren.lty, Ren.loc]; rw [h]; exact hθ, hp, ht⟩

theorem ValAdeq.ren {ρ : Ren} {v : Val} (h : ∀ l ∈ v.locs, Θ₂ (ρ.region l.pos.region) = Θ₁ l.pos.region)
    (ha : ValAdeq DD Θ₁ v) : ValAdeq DD Θ₂ (ρ.val v) := by
  cases v with
  | var => trivial
  | locval l => exact LocAdeq.ren (h l (by simp [Val.locs])) ha

mutual
/-- Freshen keeps adequacy: a `letregion` binder is renamed to a
supply region outside `dom Θ₂`, and every free region is read through the
renaming in force. -/
theorem freshenE_adeq : ∀ (e : Expr) (ρ : Ren) (s : Supply) {e' : Expr} {s' : Supply} {Θ₁ Θ₂ : Theta},
    freshenE ρ s e = some (e', s') → s.regions.Nodup → (∀ r ∈ s.regions, Θ₂ r = none) →
    (∀ r ∈ e.freeRegs, ρ.region r ∉ s.regions ∧ Θ₂ (ρ.region r) = Θ₁ r) →
    Expr.Adeq DD Θ₁ e → Expr.Adeq DD Θ₂ e'
  | .val v, ρ, s, e', s', Θ₁, Θ₂, hfr, _, _, hr, ha => by
    obtain ⟨rfl, rfl⟩ := freshenE_val hfr
    exact ValAdeq.ren (fun l hl => (hr _ (by
      simp only [Expr.freeRegs, locRegions]; exact List.mem_map_of_mem hl)).2) ha
  | .app fn ls vs, ρ, s, e', s', Θ₁, Θ₂, hfr, _, _, hr, ha => by
    obtain ⟨rfl, rfl⟩ := freshenE_app hfr
    refine ⟨fun l' hl' => ?_, fun v' hv' => ?_⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
      exact LocAdeq.ren (hr _ (by
        simp only [Expr.freeRegs, locRegions, List.mem_append]
        exact Or.inl (List.mem_map_of_mem hl))).2 (ha.1 l hl)
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hv'
      exact ValAdeq.ren (fun l hl => (hr _ (by
        simp only [Expr.freeRegs, locRegions, List.mem_append, List.mem_map, List.mem_flatMap]
        exact Or.inr ⟨l, ⟨v, hv, hl⟩, rfl⟩)).2) (ha.2 v hv)
  | .datacon K l vs, ρ, s, e', s', Θ₁, Θ₂, hfr, _, _, hr, ha => by
    obtain ⟨rfl, rfl⟩ := freshenE_datacon hfr
    refine ⟨LocAdeq.ren (hr _ (by simp [Expr.freeRegs])).2 ha.1, fun v' hv' => ?_⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hv'
    exact ValAdeq.ren (fun l hl => (hr _ (by
      simp only [Expr.freeRegs, locRegions, List.mem_cons, List.mem_map, List.mem_flatMap]
      exact Or.inr ⟨l, ⟨v, hv, hl⟩, rfl⟩)).2) (ha.2 v hv)
  | .letE x t e₁ e₂, ρ, s, e', s', Θ₁, Θ₂, hfr, hnd, hΘ, hr, ha => by
    obtain ⟨x', s₁, e₁', s₂, e₂', h₁, h₂, h₃, rfl⟩ := freshenE_letE hfr
    obtain ⟨-, hr₁, -⟩ := Supply.takeVar_eq h₁
    have hR₂ : s₂.Rest s₁ := freshenE_rest _ _ _ _ _ h₂
    refine ⟨LTyAdeq.ren (hr _ (by simp [Expr.freeRegs])).2 ha.1, ?_, ?_⟩
    · exact freshenE_adeq e₁ ρ s₁ h₂ (hr₁ ▸ hnd) (fun r h => hΘ r (hr₁ ▸ h))
        (fun r h => ⟨fun h' => (hr r (by simp [Expr.freeRegs, h])).1 (hr₁ ▸ h'),
          (hr r (by simp [Expr.freeRegs, h])).2⟩) ha.2.1
    · exact freshenE_adeq e₂ _ s₂ h₃ (hR₂.regions_nodup (hr₁ ▸ hnd))
        (fun r h => hΘ r (hr₁ ▸ hR₂.regions_sub h))
        (fun r h => ⟨fun h' => (hr r (by simp [Expr.freeRegs, h])).1 (hr₁ ▸ hR₂.regions_sub h'),
          (hr r (by simp [Expr.freeRegs, h])).2⟩) ha.2.2
  | .letloc l le e, ρ, s, e', s', Θ₁, Θ₂, hfr, hnd, hΘ, hr, ha => by
    obtain ⟨a', s₁, e₁', h₁, h₂, rfl⟩ := freshenE_letloc hfr
    obtain ⟨-, hr₁, -⟩ := Supply.takeAtom_eq h₁
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨τ, hτ, hd⟩ := ha.1
      refine ⟨τ, ?_, hd⟩
      show Θ₂ (ρ.region l.pos.region) = some τ
      rw [(hr _ (by simp [Expr.freeRegs])).2]; exact hτ
    · have hlocs : ∀ m ∈ le.locs, Θ₂ (ρ.region m.pos.region) = Θ₁ m.pos.region := fun m hm =>
        (hr _ (by simp only [Expr.freeRegs, locRegions, List.mem_cons, List.mem_append, List.mem_map]
                  exact Or.inr (Or.inl (Or.inl ⟨m, hm, rfl⟩)))).2
      have hb : ∀ r ∈ le.bareRegions, Θ₂ (ρ.region r) = Θ₁ r := fun r h =>
        (hr _ (by simp only [Expr.freeRegs, List.mem_cons, List.mem_append]; tauto)).2
      have hle := ha.2.1
      cases le with
      | start R τ =>
        exact ⟨show Θ₂ (ρ.region R) = some τ by rw [hb R (by simp [LocExpr.bareRegions])]; exact hle.1,
          hle.2⟩
      | advTags m K => exact LocAdeq.ren (hlocs m (by simp [LocExpr.locs])) hle
      | after t => exact LTyAdeq.ren (hlocs t.loc (by simp [LocExpr.locs])) hle
      | advField m K j t =>
        exact ⟨LocAdeq.ren (hlocs m (by simp [LocExpr.locs])) hle.1,
          LTyAdeq.ren (hlocs t.loc (by simp [LocExpr.locs])) hle.2⟩
    · exact freshenE_adeq e _ s₁ h₂ (hr₁ ▸ hnd) (fun r h => hΘ r (hr₁ ▸ h))
        (fun r h => ⟨fun h' => (hr r (by simp [Expr.freeRegs, h])).1 (hr₁ ▸ h'),
          (hr r (by simp [Expr.freeRegs, h])).2⟩) ha.2.2
  | .letregion R τ e, ρ, s, e', s', Θ₁, Θ₂, hfr, hnd, hΘ, hr, ha => by
    obtain ⟨R', s₁, e₁', h₁, h₂, rfl⟩ := freshenE_letregion hfr
    obtain ⟨hsr, -, -⟩ := Supply.takeRegion_eq h₁
    have hR's : R' ∈ s.regions := by rw [hsr]; exact List.mem_cons_self
    have hnd₁ : s₁.regions.Nodup := by rw [hsr] at hnd; exact (List.nodup_cons.1 hnd).2
    have hR's₁ : R' ∉ s₁.regions := by rw [hsr] at hnd; exact (List.nodup_cons.1 hnd).1
    obtain ⟨hdom, hdecl, hbody⟩ := ha
    refine ⟨hΘ R' hR's, hdecl, freshenE_adeq e _ s₁ h₂ hnd₁ (fun r h => ?_) (fun r h => ?_) hbody⟩
    · have hne : r ≠ R' := fun e' => hR's₁ (e' ▸ h)
      rw [Function.update_of_ne hne]; exact hΘ r (by rw [hsr]; exact List.mem_cons_of_mem _ h)
    · by_cases hrR : r = R
      · subst hrR; simp [hR's₁]
      · have hr' := hr r (by simp only [Expr.freeRegs, List.mem_filter]; exact ⟨h, by simpa using hrR⟩)
        have hne : ρ.region r ≠ R' := fun e' => hr'.1 (e' ▸ hR's)
        have e1 : ({ ρ with region := Function.update ρ.region R R' } : Ren).region r = ρ.region r := by
          show Function.update ρ.region R R' r = ρ.region r
          rw [Function.update_of_ne hrR]
        rw [e1]
        refine ⟨fun h' => hr'.1 (by rw [hsr]; exact List.mem_cons_of_mem _ h'), ?_⟩
        rw [Function.update_of_ne hne, Function.update_of_ne hrR]; exact hr'.2
  | .case v ps, ρ, s, e', s', Θ₁, Θ₂, hfr, hnd, hΘ, hr, ha => by
    obtain ⟨ps', h₁, rfl⟩ := freshenE_case hfr
    refine ⟨ValAdeq.ren (fun l hl => (hr _ (by
      simp only [Expr.freeRegs, locRegions, List.mem_append, List.mem_map]
      exact Or.inl ⟨l, hl, rfl⟩)).2) ha.1, freshenPats_adeq ps ρ s h₁ hnd hΘ
        (fun r h => hr r (by simp only [Expr.freeRegs, List.mem_append]; exact Or.inr h)) ha.2⟩
theorem freshenPats_adeq : ∀ (ps : List Pat) (ρ : Ren) (s : Supply) {ps' : List Pat} {s' : Supply}
    {Θ₁ Θ₂ : Theta},
    freshenPats ρ s ps = some (ps', s') → s.regions.Nodup → (∀ r ∈ s.regions, Θ₂ r = none) →
    (∀ r ∈ Pat.listFreeRegs ps, ρ.region r ∉ s.regions ∧ Θ₂ (ρ.region r) = Θ₁ r) →
    Pat.listAdeq DD Θ₁ ps → Pat.listAdeq DD Θ₂ ps'
  | [], ρ, s, ps', s', Θ₁, Θ₂, hfr, _, _, _, _ => by
    simp only [freshenPats, Option.some.injEq, Prod.mk.injEq] at hfr
    obtain ⟨rfl, rfl⟩ := hfr; trivial
  | .mk K bs e :: ps, ρ, s, ps', s', Θ₁, Θ₂, hfr, hnd, hΘ, hr, ha => by
    obtain ⟨names, s₁, e', s₂, ps₁, h₁, h₂, h₃, rfl⟩ := freshenPats_cons hfr
    obtain ⟨-, -, -, hr₁⟩ := Supply.takeBinders_eq h₁
    have hR₂ : s₂.Rest s₁ := freshenE_rest _ _ _ _ _ h₂
    obtain ⟨⟨hbs, hae⟩, hps⟩ := ha
    refine ⟨⟨fun b hb => ?_, freshenE_adeq e _ s₁ h₂ (hr₁ ▸ hnd) (fun r h => hΘ r (hr₁ ▸ h))
        (fun r h => ⟨fun h' => (hr r (by simp [Pat.listFreeRegs, Pat.freeRegs, h])).1 (hr₁ ▸ h'),
          (hr r (by simp [Pat.listFreeRegs, Pat.freeRegs, h])).2⟩) hae⟩,
      freshenPats_adeq ps ρ s₂ h₃ (hR₂.regions_nodup (hr₁ ▸ hnd))
        (fun r h => hΘ r (hr₁ ▸ hR₂.regions_sub h))
        (fun r h => ⟨fun h' => (hr r (by simp [Pat.listFreeRegs, h])).1 (hr₁ ▸ hR₂.regions_sub h'),
          (hr r (by simp [Pat.listFreeRegs, h])).2⟩) hps⟩
    simp only [Ren.clauseBinders, List.mem_map] at hb
    obtain ⟨⟨b₀, n⟩, hbn, rfl⟩ := hb
    have hb₀ : b₀ ∈ bs := (List.of_mem_zip hbn).1
    have hrel := (hr b₀.2.loc.pos.region (by
      simp only [Pat.listFreeRegs, Pat.freeRegs, locRegions, List.map_map, List.mem_append, List.mem_map,
        Function.comp]
      exact Or.inl (Or.inl ⟨b₀, hb₀, rfl⟩))).2
    obtain ⟨⟨τ, hτ, hd⟩, τR, hθ, hp, ht⟩ := hbs b₀ hb₀
    refine ⟨⟨τ, ?_, hd⟩, τR, ?_, hp, ht⟩
    · simp only [Ren.loc]; rw [hrel]; exact hτ
    · simp only [Ren.loc]; rw [hrel]; exact hθ
end

end FreshenAdeq

/-! ### `σ` keeps adequacy -/

section LocSubstAdeq
variable {σ : LocSubst} {Θ : Theta}

theorem LocAdeq.locSubst (hloc : ∀ l, LocAdeq DD Θ l → LocAdeq DD Θ (σ.loc l))
    (hfix : ∀ l : Loc, Θ l.pos.region = none → σ.loc l = l) {Θ' : Theta} (hext : Theta.Ext Θ Θ')
    {l : Loc} (ha : LocAdeq DD Θ' l) : LocAdeq DD Θ' (σ.loc l) := by
  cases hθ : Θ l.pos.region with
  | none => rw [hfix l hθ]; exact ha
  | some τ =>
    obtain ⟨τ', hτ', hd⟩ := ha
    have : τ' = τ := by rw [hext _ _ hθ] at hτ'; exact (Option.some.inj hτ').symm
    subst this
    obtain ⟨τ₂, hτ₂, hd₂⟩ := hloc l ⟨τ', hθ, hd⟩
    exact ⟨τ₂, hext _ _ hτ₂, hd₂⟩

theorem ValAdeq.locSubst (hloc : ∀ l, LocAdeq DD Θ l → LocAdeq DD Θ (σ.loc l))
    (hfix : ∀ l : Loc, Θ l.pos.region = none → σ.loc l = l) {Θ' : Theta} (hext : Theta.Ext Θ Θ')
    {v : Val} (ha : ValAdeq DD Θ' v) : ValAdeq DD Θ' (v.mapLocs σ.loc) := by
  cases v with
  | var => trivial
  | locval l => exact LocAdeq.locSubst hloc hfix hext ha

theorem LTyAdeq.locSubst (hlty : ∀ t : LTy, LTyAdeq DD Θ t → LTyAdeq DD Θ (t.mapLoc σ.loc))
    (hfix : ∀ l : Loc, Θ l.pos.region = none → σ.loc l = l) {Θ' : Theta} (hext : Theta.Ext Θ Θ')
    {t : LTy} (ha : LTyAdeq DD Θ' t) : LTyAdeq DD Θ' (t.mapLoc σ.loc) := by
  cases hθ : Θ t.loc.pos.region with
  | none => rw [LTy.mapLoc, hfix t.loc hθ]; exact ha
  | some τ =>
    obtain ⟨⟨τ', hτ', hd⟩, τR, hθR, hp, ht⟩ := ha
    have e₁ : τ' = τ := by rw [hext _ _ hθ] at hτ'; exact (Option.some.inj hτ').symm
    have e₂ : τR = τ := by rw [hext _ _ hθ] at hθR; exact (Option.some.inj hθR).symm
    rw [e₁] at hd
    rw [e₂] at hp ht
    obtain ⟨⟨τ₂, hτ₂, hd₂⟩, τR₂, hθ₂, hp₂, ht₂⟩ := hlty t ⟨⟨τ, hθ, hd⟩, τ, hθ, hp, ht⟩
    exact ⟨⟨τ₂, hext _ _ hτ₂, hd₂⟩, τR₂, hext _ _ hθ₂, hp₂, ht₂⟩

theorem LocExprAdeq.locSubst (hloc : ∀ l, LocAdeq DD Θ l → LocAdeq DD Θ (σ.loc l))
    (hlty : ∀ t : LTy, LTyAdeq DD Θ t → LTyAdeq DD Θ (t.mapLoc σ.loc))
    (hfix : ∀ l : Loc, Θ l.pos.region = none → σ.loc l = l) {Θ' : Theta} (hext : Theta.Ext Θ Θ')
    {le : LocExpr} (ha : LocExprAdeq DD Θ' le) : LocExprAdeq DD Θ' (le.mapLocs σ.loc id) := by
  cases le with
  | start R τ => exact ha
  | advTags m K => exact LocAdeq.locSubst hloc hfix hext ha
  | after t => exact LTyAdeq.locSubst hlty hfix hext ha
  | advField m K j t => exact ⟨LocAdeq.locSubst hloc hfix hext ha.1, LTyAdeq.locSubst hlty hfix hext ha.2⟩

mutual
/-- `σ` keeps adequacy at every extension of `Θ` by regions outside `dom Θ`
(a body's binders): it sends a location adequate at `Θ` to one adequate at
`Θ` and fixes every location at a region outside `dom Θ`. -/
theorem Expr.adeq_locSubst (hloc : ∀ l, LocAdeq DD Θ l → LocAdeq DD Θ (σ.loc l))
    (hlty : ∀ t : LTy, LTyAdeq DD Θ t → LTyAdeq DD Θ (t.mapLoc σ.loc))
    (hfix : ∀ l : Loc, Θ l.pos.region = none → σ.loc l = l) :
    ∀ (e : Expr) {Θ' : Theta}, Theta.Ext Θ Θ' → Expr.Adeq DD Θ' e → Expr.Adeq DD Θ' (e.mapLocs σ.loc id)
  | .val v, Θ', hext, ha => ValAdeq.locSubst hloc hfix hext ha
  | .app fn ls vs, Θ', hext, ha =>
    ⟨fun l' hl' => by
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
        exact LocAdeq.locSubst hloc hfix hext (ha.1 l hl),
      fun v' hv' => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hv'
        exact ValAdeq.locSubst hloc hfix hext (ha.2 v hv)⟩
  | .datacon K l vs, Θ', hext, ha =>
    ⟨LocAdeq.locSubst hloc hfix hext ha.1, fun v' hv' => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hv'
      exact ValAdeq.locSubst hloc hfix hext (ha.2 v hv)⟩
  | .letE x t e₁ e₂, Θ', hext, ha =>
    ⟨LTyAdeq.locSubst hlty hfix hext ha.1, Expr.adeq_locSubst hloc hlty hfix e₁ hext ha.2.1,
      Expr.adeq_locSubst hloc hlty hfix e₂ hext ha.2.2⟩
  | .letloc l le e, Θ', hext, ha =>
    ⟨LocAdeq.locSubst hloc hfix hext ha.1, LocExprAdeq.locSubst hloc hlty hfix hext ha.2.1,
      Expr.adeq_locSubst hloc hlty hfix e hext ha.2.2⟩
  | .letregion R τ e, Θ', hext, ha =>
    ⟨ha.1, ha.2.1, Expr.adeq_locSubst hloc hlty hfix e (hext.trans (Theta.ext_update ha.1 τ)) ha.2.2⟩
  | .case v ps, Θ', hext, ha =>
    ⟨ValAdeq.locSubst hloc hfix hext ha.1, Pat.listAdeq_locSubst hloc hlty hfix ps hext ha.2⟩
theorem Pat.listAdeq_locSubst (hloc : ∀ l, LocAdeq DD Θ l → LocAdeq DD Θ (σ.loc l))
    (hlty : ∀ t : LTy, LTyAdeq DD Θ t → LTyAdeq DD Θ (t.mapLoc σ.loc))
    (hfix : ∀ l : Loc, Θ l.pos.region = none → σ.loc l = l) :
    ∀ (ps : List Pat) {Θ' : Theta}, Theta.Ext Θ Θ' → Pat.listAdeq DD Θ' ps →
      Pat.listAdeq DD Θ' (Pat.listMapLocs σ.loc id ps)
  | [], _, _, _ => trivial
  | .mk K bs e :: ps, Θ', hext, ha =>
    ⟨⟨fun b hb => by
        obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb
        exact LTyAdeq.locSubst hlty hfix hext (ha.1.1 b₀ hb₀),
      Expr.adeq_locSubst hloc hlty hfix e hext ha.1.2⟩,
      Pat.listAdeq_locSubst hloc hlty hfix ps hext ha.2⟩
end

end LocSubstAdeq

/-- The D-App reduct is adequate: the declaration body is, Freshen
renames its region binders to supply regions outside `dom Θ`, `σ` sends a
location at a quantified region to the call's (adequate) one, coherently at
the scheme's root agreement, and the arguments are adequate values. -/
theorem app_reduct_adeq {f : Var} {locs : List Loc} {vs : List Val}
    (happ : Expr.Adeq DD Θ (.app f locs vs))
    (hsch₀ : ∀ fd ∈ FD, (∀ t ∈ fd.scheme.args, Θ t.loc.pos.region = some t.ty) ∧
      Θ fd.scheme.res.loc.pos.region = some fd.scheme.res.ty)
    (hbodies : ∀ fd ∈ FD, Expr.Adeq DD Θ fd.body)
    {ts : Scheme} {xs : List Var} {body e₀ : Expr} {s rest : Supply} {lout : Loc} {τro : Ty}
    (hfun : FunctionLookup FD f ts xs body) (hshape : ts.Shaped vs.length)
    (hlocs : locs.length = vs.length + 1)
    (hout : locs[vs.length]? = some lout) (hR : Θ lout.pos.region = some τro)
    (hτ : TypeAt DD τro lout.pos.path ts.res.ty)
    (hcoh : ∀ i (hi : i < locs.length) (ha : i < ts.args.length),
      ∃ τR, Θ locs[i].pos.region = some τR ∧ TypeAt DD τR locs[i].pos.path ts.args[i].ty)
    (hfr : freshenE Ren.id s body = some (e₀, rest))
    (hsnd : s.regions.Nodup) (hsΘ : ∀ r ∈ s.regions, Θ r = none)
    (hsF : ∀ r ∈ s.regions, r ∉ funsRegions FD) :
    Expr.Adeq DD Θ ((LocSubst.expr ⟨ts.quant, locs⟩ e₀).substVec xs vs) := by
  obtain ⟨fd, hfd, -, hts, -, hbody, -⟩ := hfun
  set σ : LocSubst := ⟨ts.quant, locs⟩ with hσ
  have hlen : σ.roots.length = σ.targets.length := by simp [hσ, hshape.1, hlocs]
  have hlo : lout ∈ locs := List.mem_of_getElem? hout
  -- the scheme's root agreement at a target: `typeAt(τ_{R'}, π') = τ_R`
  have htgt : ∀ k (hk : k < σ.roots.length), ∀ τR, Θ σ.roots[k].2 = some τR →
      ∃ τ', Θ (σ.targets[k]'(hlen ▸ hk)).pos.region = some τ' ∧
        TypeAt DD τ' (σ.targets[k]'(hlen ▸ hk)).pos.path τR := by
    intro k hk τR hθ
    have hk' : k < locs.length := by simpa [hσ, hshape.1, hlocs] using hk
    have hkq : k < ts.quant.length := by simpa [hσ] using hk
    have hsch := hsch₀ fd hfd
    rw [hts] at hsch
    by_cases hkn : k < vs.length
    · have hka : k < ts.args.length := by rw [hshape.2.1]; exact hkn
      obtain ⟨τ', hθ', hT⟩ := hcoh k hk' hka
      have hroot := hshape.2.2.1 k hkn hka hkq
      have hargs := hsch.1 _ (List.getElem_mem hka)
      rw [hroot] at hargs
      simp only [Loc.root] at hargs
      have : τR = ts.args[k].ty := by
        rw [show σ.roots[k].2 = ts.quant[k].2 from rfl, hargs] at hθ; exact (Option.some.inj hθ).symm
      subst this
      exact ⟨τ', hθ', hT⟩
    · have hkn' : k = vs.length := by omega
      subst hkn'
      have hl : (σ.targets[vs.length]'(hlen ▸ hk)) = lout := by
        have := hout; rw [List.getElem?_eq_getElem hk'] at this; exact Option.some.inj this
      rw [hl]
      have hres := hshape.2.2.2 hkq
      have hrq := hsch.2
      rw [hres] at hrq
      simp only [Loc.root] at hrq
      have : τR = ts.res.ty := by
        rw [show σ.roots[vs.length].2 = ts.quant[vs.length].2 from rfl, hrq] at hθ
        exact (Option.some.inj hθ).symm
      subst this
      exact ⟨τro, hR, hτ⟩
  -- every quantified region is typed
  have hqΘ : ∀ k (hk : k < σ.roots.length), (Θ σ.roots[k].2).isSome := by
    intro k hk
    have hkq : k < ts.quant.length := by simpa [hσ] using hk
    have hsch := hsch₀ fd hfd
    rw [hts] at hsch
    by_cases hkn : k < vs.length
    · have hka : k < ts.args.length := by rw [hshape.2.1]; exact hkn
      have hargs := hsch.1 _ (List.getElem_mem hka)
      rw [hshape.2.2.1 k hkn hka hkq] at hargs
      simp only [Loc.root] at hargs
      show (Θ ts.quant[k].2).isSome
      rw [hargs]; rfl
    · have hkn' : k = vs.length := by have := hshape.1; omega
      subst hkn'
      have hrq := hsch.2
      rw [hshape.2.2.2 hkq] at hrq
      simp only [Loc.root] at hrq
      show (Θ ts.quant[vs.length].2).isSome
      rw [hrq]; rfl
  have htarget : ∀ k (hk : k < σ.roots.length), LocAdeq DD Θ (σ.targets[k]'(hlen ▸ hk)) :=
    fun k hk => happ.1 _ (List.getElem_mem _)
  have hfix : ∀ l : Loc, Θ l.pos.region = none → σ.loc l = l := by
    intro l hl
    cases htp : σ.targetPos l.pos.region with
    | none => simp only [LocSubst.loc, htp]
    | some ρ' =>
      obtain ⟨k, hk, hkR, -⟩ := LocSubst.targetPos_some hlen htp
      have := hqΘ k hk
      rw [hkR, hl] at this; cases this
  have hloc : ∀ l, LocAdeq DD Θ l → LocAdeq DD Θ (σ.loc l) := by
    intro l hl
    cases htp : σ.targetPos l.pos.region with
    | none => simp only [LocSubst.loc, htp]; exact hl
    | some ρ' =>
      obtain ⟨k, hk, -, rfl⟩ := LocSubst.targetPos_some hlen htp
      obtain ⟨τ, hτ, hd⟩ := htarget k hk
      simp only [LocSubst.loc, htp]
      exact ⟨τ, hτ, hd⟩
  have hlty : ∀ t : LTy, LTyAdeq DD Θ t → LTyAdeq DD Θ (t.mapLoc σ.loc) := by
    intro t ⟨hl, τR, hθ, hP, hT⟩
    refine ⟨hloc _ hl, ?_⟩
    simp only [LTy.mapLoc, LocSubst.loc]
    cases htp : σ.targetPos t.loc.pos.region with
    | none => exact ⟨τR, hθ, hP, hT⟩
    | some ρ' =>
      obtain ⟨k, hk, hkR, rfl⟩ := LocSubst.targetPos_some hlen htp
      rw [← hkR] at hθ
      obtain ⟨τ', hθ', hT'⟩ := htgt k hk τR hθ
      have hT'' := (hT'.append t.loc.pos.path t.ty).2 hT
      exact ⟨τ', hθ', hT''.pathOf, hT''⟩
  -- the reduct is adequate: Freshen, `σ`, the arguments
  have hbodyA : Expr.Adeq DD Θ body := hbody ▸ hbodies fd hfd
  have he₀ : Expr.Adeq DD Θ e₀ := freshenE_adeq body Ren.id s hfr hsnd hsΘ
    (fun r hr => ⟨fun h => hsF r h (FunDecl.body_regions hfd (hbody ▸ Expr.freeRegs_sub _ hr)), rfl⟩) hbodyA
  have hσe : Expr.Adeq DD Θ (σ.expr e₀) :=
    Expr.adeq_locSubst hloc hlty hfix e₀ (Theta.Ext.refl Θ) he₀
  have hsubA : SubstAdeq DD Θ (vecSubst xs vs) := by
    intro z w hz
    simp only [vecSubst, Option.map_eq_some_iff] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    exact happ.2 _ (List.of_mem_zip (List.mem_of_find?_eq_some hp)).2
  exact Expr.adeq_substV _ hsubA hσe

/-- lem:preservation-ap, item rp:invariant's adequacy: `Θ` is adequate for the
reduct's components and term, from its adequacy for the redex's.

Adequacy is read with binders, and a body may bind regions: the supply's
region facts `hsnd`, `hsΘ`, `hsF` (pairwise distinct, outside `dom Θ`, and no
declaration region: `Supply.FreshFor`) let Freshen keep the body's adequacy. -/
theorem ap_adequate {b : Boot} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {M : MEnv} {S : Store} {f : Var} {locs : List Loc} {vs : List Val}
    (had : Adequate DD FD Θ (invScope b Γ Sg C A N U M S (.app f locs vs)))
    {ts : Scheme} {xs : List Var} {body e₀ : Expr} {s rest : Supply} {lout : Loc} {τro : Ty}
    {F : Path → Option Atom}
    (hfun : FunctionLookup FD f ts xs body) (hshape : ts.Shaped vs.length)
    (hlocs : locs.length = vs.length + 1)
    (hout : locs[vs.length]? = some lout) (hR : Θ lout.pos.region = some τro)
    (hτ : TypeAt DD τro lout.pos.path ts.res.ty)
    (hcoh : ∀ i (hi : i < locs.length) (ha : i < ts.args.length),
      ∃ τR, Θ locs[i].pos.region = some τR ∧ TypeAt DD τR locs[i].pos.path ts.args[i].ty)
    (hfr : freshenE Ren.id s body = some (e₀, rest))
    (hsnd : s.regions.Nodup) (hsΘ : ∀ r ∈ s.regions, Θ r = none)
    (hsF : ∀ r ∈ s.regions, r ∉ funsRegions FD)
    (hF : A lout.pos.region = some (.started F)) :
    Adequate DD FD Θ (invScope b Γ Sg C (apA DD Θ A lout F) (N ∪ outFam DD lout ts.res.ty) U M S
      ((LocSubst.expr ⟨ts.quant, locs⟩ e₀).substVec xs vs)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := had
  have hred := app_reduct_adeq (h3.1 _ (by simp [invScope])) h5 h3.2 hfun hshape hlocs hout hR hτ hcoh hfr
    hsnd hsΘ hsF
  obtain ⟨fd, hfd, -, hts, -, hbody, -⟩ := hfun
  set σ : LocSubst := ⟨ts.quant, locs⟩ with hσ
  -- the free components' regions are the redex's
  have hsub : ∀ R, R ∈ (invScope b Γ Sg C (apA DD Θ A lout F) (N ∪ outFam DD lout ts.res.ty) U M S
      ((σ.expr e₀).substVec xs vs)).compRegions FD →
      R ∈ (invScope b Γ Sg C A N U M S (.app f locs vs)).compRegions FD := by
    intro R hR'
    simp only [AdeqScope.compRegions, invScope, List.mem_cons, List.not_mem_nil,
      exists_eq_left, Set.mem_setOf_eq, or_false, exists_eq_or_imp] at hR' ⊢
    rcases hR' with h | h | h | h | h | h | h | h
    · exact Or.inl h
    · rcases h with h | h | h
      · exact Or.inr (Or.inl (Or.inl h))
      · obtain ⟨l, hl | hl, rfl⟩ := h
        · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨l, hl, rfl⟩)))
        · rw [outPos_region (mem_outFam.1 hl).2]
          exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [AEnv.regionsOcc, hF]))))
      · exact Or.inr (Or.inl (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
      by_cases hr : R = lout.pos.region
      · subst hr; simp [AEnv.regionsOcc, hF]
      · simpa [AEnv.regionsOcc, apA, AEnv.set, Function.update_of_ne hr] using h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  refine ⟨fun R hR' => h1 R (hsub R hR'), h2, ⟨fun e he => ?_, h3.2⟩, h4, h5, h6, h7,
    fun R hR' => h8 R (hsub R hR'), h9⟩
  simp only [invScope, List.mem_singleton] at he
  subst he; exact hred

end SoCal
