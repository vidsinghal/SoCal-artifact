/-
The regions of a freshened body (def:freshen), for a body that may bind
regions (a function body may contain `letregion`). Every region of `Freshen(e)` is the image, under the
renamings in force, of a region of `e`, or a region of the supply (a
`letregion` binder's fresh name).
-/
import SoCal.Results.RegionBinders

namespace SoCal

/-- A location of the freshened term stands at the image of a location's
region of the original under the renamings in force, or at a supply region. -/
def FreshLocsOK (ρn : Ren) (s : Supply) (ls ls' : List Loc) : Prop :=
  ∀ l' ∈ ls', (∃ l ∈ ls, ρn.region l.pos.region = l'.pos.region) ∨ l'.pos.region ∈ s.regions

/-- A bare region of the freshened term is the image of a bare region of the
original, or a supply region. -/
def FreshBareOK (ρn : Ren) (s : Supply) (rs rs' : List Region) : Prop :=
  ∀ R ∈ rs', (∃ R₀ ∈ rs, ρn.region R₀ = R) ∨ R ∈ s.regions

theorem Ren.val_locs_region (ρn : Ren) (v : Val) :
    ∀ l' ∈ (ρn.val v).locs, ∃ l ∈ v.locs, ρn.region l.pos.region = l'.pos.region := by
  cases v with
  | var x => simp [Ren.val, Val.locs]
  | locval l => simp [Ren.val, Val.locs, Ren.loc]

theorem FreshLocsOK.mono {ρn : Ren} {s s₁ : Supply} {ls ls₁ ls' : List Loc} (h : FreshLocsOK ρn s₁ ls₁ ls')
    (hs : ∀ R ∈ s₁.regions, R ∈ s.regions) (hl : ∀ l ∈ ls₁, l ∈ ls) : FreshLocsOK ρn s ls ls' := by
  intro l' hl'
  rcases h l' hl' with ⟨l, h₁, h₂⟩ | h
  · exact Or.inl ⟨l, hl l h₁, h₂⟩
  · exact Or.inr (hs _ h)

theorem FreshBareOK.mono {ρn : Ren} {s s₁ : Supply} {rs rs₁ rs' : List Region} (h : FreshBareOK ρn s₁ rs₁ rs')
    (hs : ∀ R ∈ s₁.regions, R ∈ s.regions) (hr : ∀ R ∈ rs₁, R ∈ rs) : FreshBareOK ρn s rs rs' := by
  intro R hR
  rcases h R hR with ⟨R₀, h₁, h₂⟩ | h
  · exact Or.inl ⟨R₀, hr R₀ h₁, h₂⟩
  · exact Or.inr (hs _ h)

mutual
theorem freshenE_regions : ∀ (e : Expr) (ρn : Ren) (s : Supply) {e' : Expr} {s' : Supply},
    freshenE ρn s e = some (e', s') →
      FreshLocsOK ρn s e.locs e'.locs ∧ FreshBareOK ρn s e.bareRegions e'.bareRegions
  | .val v, ρn, s, e', s', h => by
    simp only [freshenE, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun l' hl' => Or.inl (Ren.val_locs_region ρn v l' hl'), by simp [FreshBareOK, Expr.bareRegions]⟩
  | .app f ls vs, ρn, s, e', s', h => by
    simp only [freshenE, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨fun l' hl' => Or.inl ?_, by simp [FreshBareOK, Expr.bareRegions]⟩
    simp only [Expr.locs, List.mem_append, List.mem_map, List.mem_flatMap] at hl' ⊢
    rcases hl' with ⟨l, hl, rfl⟩ | ⟨v', ⟨v, hv, rfl⟩, hl'⟩
    · exact ⟨l, Or.inl hl, rfl⟩
    · obtain ⟨l, hl, he⟩ := Ren.val_locs_region ρn v l' hl'
      exact ⟨l, Or.inr ⟨v, hv, hl⟩, he⟩
  | .datacon K l₀ vs, ρn, s, e', s', h => by
    simp only [freshenE, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨fun l' hl' => Or.inl ?_, by simp [FreshBareOK, Expr.bareRegions]⟩
    simp only [Expr.locs, List.mem_cons, List.mem_map, List.mem_flatMap] at hl' ⊢
    rcases hl' with rfl | ⟨v', ⟨v, hv, rfl⟩, hl'⟩
    · exact ⟨l₀, Or.inl rfl, rfl⟩
    · obtain ⟨l, hl, he⟩ := Ren.val_locs_region ρn v l' hl'
      exact ⟨l, Or.inr ⟨v, hv, hl⟩, he⟩
  | .letE x t e₁ e₂, ρn, s, e', s', h => by
    simp only [freshenE, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨x', s₁⟩, h₁, ⟨e₁', s₂⟩, h₂, ⟨e₂', s₃⟩, h₃, h₄⟩ := h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h₄
    obtain ⟨rfl, rfl⟩ := h₄
    have r₁ := Supply.takeVar_regions h₁
    have c₁ := (freshenE_rb e₁ ρn s₁ h₂).2.2
    obtain ⟨a₁, b₁⟩ := freshenE_regions e₁ ρn s₁ h₂
    obtain ⟨a₂, b₂⟩ := freshenE_regions e₂ _ s₂ h₃
    refine ⟨fun l' hl' => ?_, fun R hR => ?_⟩
    · simp only [Expr.locs, List.mem_cons, List.mem_append] at hl'
      rcases hl' with rfl | hl' | hl'
      · exact Or.inl ⟨t.loc, by simp [Expr.locs], by simp [Ren.lty, Ren.loc]⟩
      · exact (a₁.mono (fun R h => r₁ ▸ h) (fun l h => by simp [Expr.locs, h])) l' hl'
      · exact (a₂.mono (fun R h => r₁ ▸ c₁ R h) (fun l h => by simp [Expr.locs, h])) l' hl'
    · simp only [Expr.bareRegions, List.mem_append] at hR
      rcases hR with hR | hR
      · exact (b₁.mono (fun R h => r₁ ▸ h) (fun R h => by simp [Expr.bareRegions, h])) R hR
      · exact (b₂.mono (fun R h => r₁ ▸ c₁ R h) (fun R h => by simp [Expr.bareRegions, h])) R hR
  | .letloc l le e, ρn, s, e', s', h => by
    simp only [freshenE, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a', s₁⟩, h₁, ⟨e₁', s₂⟩, h₂, h₄⟩ := h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h₄
    obtain ⟨rfl, rfl⟩ := h₄
    have r₁ := Supply.takeAtom_regions h₁
    obtain ⟨a₁, b₁⟩ := freshenE_regions e _ s₁ h₂
    refine ⟨fun l' hl' => ?_, fun R hR => ?_⟩
    · simp only [Expr.locs, List.mem_cons, List.mem_append] at hl'
      rcases hl' with rfl | hl' | hl'
      · exact Or.inl ⟨l, by simp [Expr.locs], by simp [Ren.loc]⟩
      · refine Or.inl ?_
        cases le with
        | start R τ => simp [Ren.locExpr, LocExpr.mapLocs, LocExpr.locs] at hl'
        | advTags l₁ K =>
          simp only [Ren.locExpr, LocExpr.mapLocs, LocExpr.locs, List.mem_singleton] at hl'
          subst hl'; exact ⟨l₁, by simp [Expr.locs, LocExpr.locs], by simp [Ren.loc]⟩
        | after t =>
          simp only [Ren.locExpr, LocExpr.mapLocs, LocExpr.locs, List.mem_singleton] at hl'
          subst hl'; exact ⟨t.loc, by simp [Expr.locs, LocExpr.locs], by simp [LTy.mapLoc, Ren.loc]⟩
        | advField l₁ K j t =>
          simp only [Ren.locExpr, LocExpr.mapLocs, LocExpr.locs, List.mem_cons, List.mem_singleton,
            List.not_mem_nil, or_false] at hl'
          rcases hl' with rfl | rfl
          · exact ⟨l₁, by simp [Expr.locs, LocExpr.locs], by simp [Ren.loc]⟩
          · exact ⟨t.loc, by simp [Expr.locs, LocExpr.locs], by simp [LTy.mapLoc, Ren.loc]⟩
      · exact (a₁.mono (fun R h => r₁ ▸ h) (fun l h => by simp [Expr.locs, h])) l' hl'
    · simp only [Expr.bareRegions, List.mem_append] at hR
      rcases hR with hR | hR
      · refine Or.inl ?_
        cases le with
        | start R₀ τ =>
          simp only [Ren.locExpr, LocExpr.mapLocs, LocExpr.bareRegions, List.mem_singleton] at hR
          subst hR; exact ⟨R₀, by simp [Expr.bareRegions, LocExpr.bareRegions], rfl⟩
        | _ => simp [Ren.locExpr, LocExpr.mapLocs, LocExpr.bareRegions] at hR
      · exact (b₁.mono (fun R h => r₁ ▸ h) (fun R h => by simp [Expr.bareRegions, h])) R hR
  | .letregion R τ e, ρn, s, e', s', h => by
    simp only [freshenE, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨R', s₁⟩, h₁, ⟨e₁', s₂⟩, h₂, h₄⟩ := h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h₄
    obtain ⟨rfl, rfl⟩ := h₄
    have r₁ := Supply.takeRegion_regions h₁
    obtain ⟨a₁, b₁⟩ := freshenE_regions e _ s₁ h₂
    have hR' : R' ∈ s.regions := by rw [r₁]; exact List.mem_cons_self ..
    have hs : ∀ R₀ ∈ s₁.regions, R₀ ∈ s.regions := fun R₀ h => by rw [r₁]; exact List.mem_cons_of_mem _ h
    refine ⟨fun l' hl' => ?_, fun R₀ hR₀ => ?_⟩
    · simp only [Expr.locs] at hl'
      rcases a₁ l' hl' with ⟨l, hl, he⟩ | h
      · by_cases hlR : l.pos.region = R
        · right; rw [← he, hlR]; simpa using hR'
        · left; refine ⟨l, by simpa [Expr.locs] using hl, ?_⟩
          rw [← he]; simp [Function.update_of_ne hlR]
      · exact Or.inr (hs _ h)
    · simp only [Expr.bareRegions, List.mem_cons] at hR₀
      rcases hR₀ with rfl | hR₀
      · exact Or.inr hR'
      · rcases b₁ R₀ hR₀ with ⟨R₁, h₁, he⟩ | h
        · by_cases hR₁ : R₁ = R
          · right; rw [← he, hR₁]; simpa using hR'
          · left; refine ⟨R₁, by simp [Expr.bareRegions, h₁], ?_⟩
            rw [← he]; simp [Function.update_of_ne hR₁]
        · exact Or.inr (hs _ h)
  | .case v ps, ρn, s, e', s', h => by
    simp only [freshenE, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨ps', s₁⟩, h₁, h₄⟩ := h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h₄
    obtain ⟨rfl, rfl⟩ := h₄
    obtain ⟨a₁, b₁⟩ := freshenPats_regions ps ρn s h₁
    refine ⟨fun l' hl' => ?_, fun R hR => ?_⟩
    · simp only [Expr.locs, List.mem_append] at hl'
      rcases hl' with hl' | hl'
      · obtain ⟨l, hl, he⟩ := Ren.val_locs_region ρn v l' hl'
        exact Or.inl ⟨l, by simp [Expr.locs, hl], he⟩
      · exact (a₁.mono (fun R h => h) (fun l h => by simp [Expr.locs, h])) l' hl'
    · exact b₁ R (by simpa [Expr.bareRegions] using hR)
theorem freshenPats_regions : ∀ (ps : List Pat) (ρn : Ren) (s : Supply) {ps' : List Pat} {s' : Supply},
    freshenPats ρn s ps = some (ps', s') →
      FreshLocsOK ρn s (Pat.listLocs ps) (Pat.listLocs ps') ∧
        FreshBareOK ρn s (Pat.listBareRegions ps) (Pat.listBareRegions ps')
  | [], ρn, s, ps', s', h => by
    simp only [freshenPats, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [FreshLocsOK, Pat.listLocs], by simp [FreshBareOK, Pat.listBareRegions]⟩
  | .mk K bs e :: ps, ρn, s, ps', s', h => by
    simp only [freshenPats, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨names, s₁⟩, h₁, ⟨e', s₂⟩, h₂, ⟨ps'', s₃⟩, h₃, h₄⟩ := h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h₄
    obtain ⟨rfl, rfl⟩ := h₄
    have r₁ := Supply.takeBinders_regions h₁
    have c₁ := (freshenE_rb e _ s₁ h₂).2.2
    obtain ⟨a₁, b₁⟩ := freshenE_regions e _ s₁ h₂
    obtain ⟨a₂, b₂⟩ := freshenPats_regions ps ρn s₂ h₃
    refine ⟨fun l' hl' => ?_, fun R hR => ?_⟩
    · simp only [Pat.listLocs, Pat.locs, List.mem_append] at hl'
      rcases hl' with (hl' | hl') | hl'
      · refine Or.inl ?_
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl'
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
        refine ⟨p.1.2.loc, ?_, by simp [Ren.loc]⟩
        simp only [Pat.listLocs, Pat.locs, List.mem_append, List.mem_map]
        exact Or.inl (Or.inl ⟨p.1, (List.of_mem_zip hp).1, rfl⟩)
      · exact (a₁.mono (fun R h => r₁ ▸ h) (fun l h => by simp [Pat.listLocs, Pat.locs, h])) l' hl'
      · exact (a₂.mono (fun R h => r₁ ▸ c₁ R h) (fun l h => by simp [Pat.listLocs, h])) l' hl'
    · simp only [Pat.listBareRegions, Pat.bareRegions, List.mem_append] at hR
      rcases hR with hR | hR
      · exact (b₁.mono (fun R h => r₁ ▸ h) (fun R h => by simp [Pat.listBareRegions, Pat.bareRegions, h])) R hR
      · exact (b₂.mono (fun R h => r₁ ▸ c₁ R h) (fun R h => by simp [Pat.listBareRegions, h])) R hR
end

/-- Every region of a body freshened from the identity renaming is one of the
body's, or one of the supply's. -/
theorem freshenE_id_regions {e e' : Expr} {s s' : Supply} (h : freshenE Ren.id s e = some (e', s')) :
    ∀ R ∈ e'.regions, R ∈ e.regions ∨ R ∈ s.regions := by
  obtain ⟨a, b⟩ := freshenE_regions e Ren.id s h
  intro R hR
  simp only [Expr.regions, locRegions, List.mem_append, List.mem_map] at hR
  rcases hR with ⟨l', hl', rfl⟩ | hR
  · rcases a l' hl' with ⟨l, hl, he⟩ | h
    · left; rw [← he]; exact Expr.regions_mem_loc hl
    · exact Or.inr h
  · rcases b R hR with ⟨R₀, h₀, rfl⟩ | h
    · left; simp only [Expr.regions, List.mem_append]; exact Or.inr h₀
    · exact Or.inr h

end SoCal
