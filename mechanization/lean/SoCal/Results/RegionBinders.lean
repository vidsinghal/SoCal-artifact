/-
The regions a term's `letregion`s bind, through substitution, location
rewriting, Freshen, evaluation contexts and a basic contraction. These are the
syntactic facts the callers of lem:transport read (Results/TransportCallers).
-/
import SoCal.Results.WorldWeaken

namespace SoCal

mutual
theorem Expr.rb_substV : ∀ (e : Expr) (s : Var → Option Val),
    (e.substV s).regionBinders.map Prod.fst = e.regionBinders.map Prod.fst
  | .val _, _ => rfl
  | .app _ _ _, _ => rfl
  | .datacon _ _ _, _ => rfl
  | .letE x t e₁ e₂, s => by
    simp only [Expr.substV, Expr.regionBinders, List.map_append]
    rw [Expr.rb_substV e₁, Expr.rb_substV e₂]
  | .letloc _ _ e, s => by simp only [Expr.substV, Expr.regionBinders]; exact Expr.rb_substV e s
  | .letregion R τ e, s => by
    simp only [Expr.substV, Expr.regionBinders, List.map_cons]; rw [Expr.rb_substV e s]
  | .case _ ps, s => by simp only [Expr.substV, Expr.regionBinders]; exact Pat.rb_listSubstV ps s
theorem Pat.rb_listSubstV : ∀ (ps : List Pat) (s : Var → Option Val),
    (Pat.listRegionBinders (Pat.listSubstV s ps)).map Prod.fst = (Pat.listRegionBinders ps).map Prod.fst
  | [], _ => rfl
  | .mk K bs e :: ps, s => by
    simp only [Pat.listSubstV, Pat.substV, Pat.listRegionBinders, Pat.regionBinders, List.map_append]
    rw [Expr.rb_substV e, Pat.rb_listSubstV ps s]
end

mutual
theorem Expr.rb_mapLocs : ∀ (e : Expr) (f : Loc → Loc) (g : Region → Region),
    (e.mapLocs f g).regionBinders.map Prod.fst = (e.regionBinders.map Prod.fst).map g
  | .val _, _, _ => rfl
  | .app _ _ _, _, _ => rfl
  | .datacon _ _ _, _, _ => rfl
  | .letE x t e₁ e₂, f, g => by
    simp only [Expr.mapLocs, Expr.regionBinders, List.map_append]
    rw [Expr.rb_mapLocs e₁, Expr.rb_mapLocs e₂]
  | .letloc _ _ e, f, g => by simp only [Expr.mapLocs, Expr.regionBinders]; exact Expr.rb_mapLocs e f g
  | .letregion R τ e, f, g => by
    simp only [Expr.mapLocs, Expr.regionBinders, List.map_cons]; rw [Expr.rb_mapLocs e f g]
  | .case _ ps, f, g => by simp only [Expr.mapLocs, Expr.regionBinders]; exact Pat.rb_listMapLocs ps f g
theorem Pat.rb_listMapLocs : ∀ (ps : List Pat) (f : Loc → Loc) (g : Region → Region),
    (Pat.listRegionBinders (Pat.listMapLocs f g ps)).map Prod.fst =
      ((Pat.listRegionBinders ps).map Prod.fst).map g
  | [], _, _ => rfl
  | .mk K bs e :: ps, f, g => by
    simp only [Pat.listMapLocs, Pat.mapLocs, Pat.listRegionBinders, Pat.regionBinders, List.map_append]
    rw [Expr.rb_mapLocs e, Pat.rb_listMapLocs ps f g]
end

/-! ### Freshen -/

theorem Supply.takeVar_regions {s s' : Supply} {x : Var} (h : s.takeVar = some (x, s')) :
    s'.regions = s.regions := by
  unfold Supply.takeVar at h
  split at h <;> simp_all
  obtain ⟨-, rfl⟩ := h; rfl

theorem Supply.takeAtom_regions {s s' : Supply} {a : Atom} (h : s.takeAtom = some (a, s')) :
    s'.regions = s.regions := by
  unfold Supply.takeAtom at h
  split at h <;> simp_all
  obtain ⟨-, rfl⟩ := h; rfl

theorem Supply.takeRegion_regions {s s' : Supply} {R : Region} (h : s.takeRegion = some (R, s')) :
    s.regions = R :: s'.regions := by
  unfold Supply.takeRegion at h
  split at h
  · rename_i r rs hr
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simpa using hr
  · simp at h

theorem Supply.takeBinders_regions : ∀ {s s' : Supply} {bs : List (Var × LTy)} {r : List (Var × Atom)},
    s.takeBinders bs = some (r, s') → s'.regions = s.regions
  | s, s', [], r, h => by
    simp only [Supply.takeBinders, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
  | s, s', _ :: bs, r, h => by
    simp only [Supply.takeBinders, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨x, s₁⟩, h₁, ⟨a, s₂⟩, h₂, ⟨r', s₃⟩, h₃, h₄⟩ := h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h₄
    rw [← h₄.2, Supply.takeBinders_regions h₃, Supply.takeAtom_regions h₂, Supply.takeVar_regions h₁]

/-- What Freshen does to the region binders: each is a region of the supply,
there are none where the body had none, and the supply only shrinks. -/
def FreshenRB (e e' : Expr) (s s' : Supply) : Prop :=
  (∀ R ∈ e'.regionBinders.map Prod.fst, R ∈ s.regions) ∧
  (e.regionBinders = [] → e'.regionBinders = []) ∧ (∀ R ∈ s'.regions, R ∈ s.regions)

def FreshenPRB (ps ps' : List Pat) (s s' : Supply) : Prop :=
  (∀ R ∈ (Pat.listRegionBinders ps').map Prod.fst, R ∈ s.regions) ∧
  (Pat.listRegionBinders ps = [] → Pat.listRegionBinders ps' = []) ∧ (∀ R ∈ s'.regions, R ∈ s.regions)

mutual
theorem freshenE_rb : ∀ (e : Expr) (ρn : Ren) (s : Supply) {e' : Expr} {s' : Supply},
    freshenE ρn s e = some (e', s') → FreshenRB e e' s s'
  | .val v, ρn, s, e', s', h => by
    simp only [freshenE, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [Expr.regionBinders], fun _ => rfl, fun _ h => h⟩
  | .app f ls vs, ρn, s, e', s', h => by
    simp only [freshenE, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [Expr.regionBinders], fun _ => rfl, fun _ h => h⟩
  | .datacon K l vs, ρn, s, e', s', h => by
    simp only [freshenE, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [Expr.regionBinders], fun _ => rfl, fun _ h => h⟩
  | .letE x t e₁ e₂, ρn, s, e', s', h => by
    simp only [freshenE, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨x', s₁⟩, h₁, ⟨e₁', s₂⟩, h₂, ⟨e₂', s₃⟩, h₃, h₄⟩ := h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h₄
    obtain ⟨rfl, rfl⟩ := h₄
    have r₁ := Supply.takeVar_regions h₁
    obtain ⟨a₁, b₁, c₁⟩ := freshenE_rb e₁ ρn s₁ h₂
    obtain ⟨a₂, b₂, c₂⟩ := freshenE_rb e₂ _ s₂ h₃
    refine ⟨fun R hR => ?_, fun h => ?_, fun R hR => r₁ ▸ c₁ R (c₂ R hR)⟩
    · simp only [Expr.regionBinders, List.map_append, List.mem_append] at hR
      rcases hR with hR | hR
      · exact r₁ ▸ a₁ R hR
      · exact r₁ ▸ c₁ R (a₂ R hR)
    · simp only [Expr.regionBinders, List.append_eq_nil_iff] at h ⊢
      exact ⟨b₁ h.1, b₂ h.2⟩
  | .letloc l le e, ρn, s, e', s', h => by
    simp only [freshenE, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a', s₁⟩, h₁, ⟨e₁', s₂⟩, h₂, h₄⟩ := h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h₄
    obtain ⟨rfl, rfl⟩ := h₄
    have r₁ := Supply.takeAtom_regions h₁
    obtain ⟨a₁, b₁, c₁⟩ := freshenE_rb e _ s₁ h₂
    exact ⟨fun R hR => r₁ ▸ a₁ R (by simpa [Expr.regionBinders] using hR),
      fun h => by simpa [Expr.regionBinders] using b₁ (by simpa [Expr.regionBinders] using h),
      fun R hR => r₁ ▸ c₁ R hR⟩
  | .letregion R τ e, ρn, s, e', s', h => by
    simp only [freshenE, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨R', s₁⟩, h₁, ⟨e₁', s₂⟩, h₂, h₄⟩ := h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h₄
    obtain ⟨rfl, rfl⟩ := h₄
    have r₁ := Supply.takeRegion_regions h₁
    obtain ⟨a₁, b₁, c₁⟩ := freshenE_rb e _ s₁ h₂
    refine ⟨fun R₀ hR => ?_, fun h => by simp [Expr.regionBinders] at h, fun R₀ hR => ?_⟩
    · simp only [Expr.regionBinders, List.map_cons, List.mem_cons] at hR
      rw [r₁]
      rcases hR with rfl | hR
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (a₁ R₀ hR)
    · rw [r₁]; exact List.mem_cons_of_mem _ (c₁ R₀ hR)
  | .case v ps, ρn, s, e', s', h => by
    simp only [freshenE, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨ps', s₁⟩, h₁, h₄⟩ := h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h₄
    obtain ⟨rfl, rfl⟩ := h₄
    obtain ⟨a₁, b₁, c₁⟩ := freshenPats_rb ps ρn s h₁
    exact ⟨fun R hR => a₁ R (by simpa [Expr.regionBinders] using hR),
      fun h => by simpa [Expr.regionBinders] using b₁ (by simpa [Expr.regionBinders] using h), c₁⟩
theorem freshenPats_rb : ∀ (ps : List Pat) (ρn : Ren) (s : Supply) {ps' : List Pat} {s' : Supply},
    freshenPats ρn s ps = some (ps', s') → FreshenPRB ps ps' s s'
  | [], ρn, s, ps', s', h => by
    simp only [freshenPats, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [Pat.listRegionBinders], fun _ => rfl, fun _ h => h⟩
  | .mk K bs e :: ps, ρn, s, ps', s', h => by
    simp only [freshenPats, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨names, s₁⟩, h₁, ⟨e', s₂⟩, h₂, ⟨ps'', s₃⟩, h₃, h₄⟩ := h
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at h₄
    obtain ⟨rfl, rfl⟩ := h₄
    have r₁ := Supply.takeBinders_regions h₁
    obtain ⟨a₁, b₁, c₁⟩ := freshenE_rb e _ s₁ h₂
    obtain ⟨a₂, b₂, c₂⟩ := freshenPats_rb ps ρn s₂ h₃
    refine ⟨fun R hR => ?_, fun h => ?_, fun R hR => r₁ ▸ c₁ R (c₂ R hR)⟩
    · simp only [Pat.listRegionBinders, Pat.regionBinders, List.map_append, List.mem_append] at hR
      rcases hR with hR | hR
      · exact r₁ ▸ a₁ R hR
      · exact r₁ ▸ c₁ R (a₂ R hR)
    · simp only [Pat.listRegionBinders, Pat.regionBinders, List.append_eq_nil_iff] at h ⊢
      exact ⟨b₁ h.1, b₂ h.2⟩
end

/-! ### Evaluation contexts -/

/-- The regions the `let` layers of a context bind (in their continuations). -/
def Ctx.boundRegions : Ctx → List Region
  | .hole => []
  | .letC _ _ E e₂ => E.boundRegions ++ e₂.boundRegions

theorem Ctx.boundRegions_fill (E : Ctx) (r : Expr) {R : Region} :
    R ∈ (E.fill r).boundRegions ↔ R ∈ r.boundRegions ∨ R ∈ E.boundRegions := by
  induction E with
  | hole => simp [Ctx.fill, Ctx.boundRegions]
  | letC x t E e₂ ih =>
    simp only [Ctx.fill, Ctx.boundRegions, Expr.boundRegions, Expr.regionBinders, List.map_append,
      List.mem_append] at ih ⊢
    rw [ih]; tauto

/-! ### A basic contraction -/

variable {DD : Decls} {FD : List FunDecl}

/-- A reduct binds only regions its redex binds or the contraction freshens. -/
theorem BStep.rb_reduct {whole : Expr} {Θ : Theta} {S : Store} {M : MEnv} {r : Expr} {Θ' : Theta} {S' : Store}
    {M' : MEnv} {r' : Expr} (B : BStep DD FD whole Θ S M r Θ' S' M' r') :
    ∀ R ∈ r'.boundRegions, R ∈ r.boundRegions ∨ R ∈ B.freshRegions := by
  intro R hR
  cases B with
  | letVal x t v₁ e₂ =>
    left
    simp only [Expr.boundRegions, Expr.subst1, Expr.rb_substV] at hR
    simp [Expr.boundRegions, Expr.regionBinders, hR]
  | letRegion R₀ τ e Rf hfresh hred =>
    subst hred
    left; simp only [Expr.boundRegions, Expr.rb_openRegion] at hR
    simp only [Expr.boundRegions, Expr.regionBinders, List.map_cons, List.mem_cons]
    exact Or.inr hR
  | letLocStart L R₀ τ e Lf c hτ hc hfresh hred =>
    subst hred
    left; simp only [Expr.boundRegions, Expr.rb_openAtom] at hR
    simpa [Expr.boundRegions, Expr.regionBinders] using hR
  | letLocTags L L' ρ K e Lf c hc hfresh hred =>
    subst hred
    left; simp only [Expr.boundRegions, Expr.rb_openAtom] at hR
    simpa [Expr.boundRegions, Expr.regionBinders] using hR
  | letLocField L L' L₀ ρ K j τ' e Lf c cK g hc hcK D hfresh hred =>
    subst hred
    left; simp only [Expr.boundRegions, Expr.rb_openAtom] at hR
    simpa [Expr.boundRegions, Expr.regionBinders] using hR
  | letLocAfter L L' ρ τ' e Lf c c' hc D hfresh hred =>
    subst hred
    left; simp only [Expr.boundRegions, Expr.rb_openAtom] at hR
    simpa [Expr.boundRegions, Expr.regionBinders] using hR
  | dataCon => simp [Expr.boundRegions, Expr.regionBinders] at hR
  | case ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs hc hread hK hpat huniq hn hbty hm hp hd₀ hcj fac hd
      hf₀ self hLfs hLnd hfresh hpos hxnd hand hcd hnc hred =>
    subst hred
    left
    simp only [Expr.boundRegions, Expr.substVec, Expr.rb_substV, Expr.rb_openAtoms] at hR
    simp only [Expr.boundRegions, Expr.regionBinders, List.mem_map, Pat.mem_listRegionBinders] at hR ⊢
    obtain ⟨⟨R', b⟩, hb, rfl⟩ := hR
    exact ⟨(R', b), ⟨_, List.mem_of_getElem? hpat, by simpa [Pat.regionBinders] using hb⟩, rfl⟩
  | app f locs vs ts xs e e₀ s rest hfun hshape hxs hlocs hcons hs hfr =>
    right
    simp only [Expr.boundRegions, Expr.substVec, Expr.rb_substV, LocSubst.expr, Expr.rb_mapLocs,
      List.map_id] at hR
    exact (freshenE_rb e Ren.id s hfr).1 R hR

/-- The regions a contraction freshens occur nowhere in the whole term. -/
theorem BStep.fresh_not_whole {whole : Expr} {Θ : Theta} {S : Store} {M : MEnv} {r : Expr} {Θ' : Theta}
    {S' : Store} {M' : MEnv} {r' : Expr} (B : BStep DD FD whole Θ S M r Θ' S' M' r') :
    ∀ R ∈ B.freshRegions, R ∉ whole.regions := by
  intro R hR
  cases B with
  | letRegion R₀ τ e Rf hfresh =>
    simp only [BStep.freshRegions, List.mem_singleton] at hR; subst hR; exact hfresh.2.2.1
  | app f locs vs ts xs e e₀ s rest hfun hshape hxs hlocs hcons hs hfr =>
    exact (hs.2.2.2.2.1 R hR).2.2.1
  | _ => simp [BStep.freshRegions] at hR

/-- The atoms a contraction freshens are fresh for its complete term. -/
theorem BStep.freshAtoms_fresh {whole : Expr} {Θ₀ : Theta} {S : Store} {M : MEnv} {r : Expr}
    {Θ₁ : Theta} {S₁ : Store} {M₁ : MEnv} {r₁ : Expr} (B : BStep DD FD whole Θ₀ S M r Θ₁ S₁ M₁ r₁) :
    ∀ a ∈ B.freshAtoms, FreshAtomDyn FD M whole a := by
  cases B with
  | letLocStart L R τ e Lf c hτ hc hf => intro a ha; simp [BStep.freshAtoms] at ha; subst ha; exact hf
  | letLocTags L L' ρ K e Lf c hc hf => intro a ha; simp [BStep.freshAtoms] at ha; subst ha; exact hf
  | letLocField L L' L₀ ρ K j τ' e Lf c cK g hc hcK Dv hf =>
    intro a ha; simp [BStep.freshAtoms] at ha; subst ha; exact hf
  | letLocAfter L L' ρ τ' e Lf c c' hc Dv hf => intro a ha; simp [BStep.freshAtoms] at ha; subst ha; exact hf
  | case ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs hc hread hK hpat _huniq hn _hbty hm hp hd₀ hcj fac hd hf₀ self
      hLfs hLnd hf => exact hf
  | app f locs vs ts xs e e₀ s rest hfun hshape hxs hlocs hcons hs hfr => exact hs.2.2.2.1
  | _ => intro a ha; simp [BStep.freshAtoms] at ha

/-! ### The output keys of a clause-complete derivation -/

variable {Θ : Theta}

/-- A clause-complete derivation's output allocation environment keys only its
input's keys and regions its own subject binds (T-LetRegion's insertions). -/
theorem HasType.outKeys {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) :
    ∀ R, (J.A' R).isSome → (J.A R).isSome ∨ R ∈ J.e.boundRegions := by
  refine HasType.rec
    (motive_1 := fun Θ J D => D.ClauseComplete → ∀ R, (J.A' R).isSome → (J.A R).isSome ∨ R ∈ J.e.boundRegions)
    (motive_2 := fun Θ J D => D.ClauseComplete → ∀ R, (J.A' R).isSome → (J.A R).isSome ∨
      R ∈ J.pat.regionBinders.map Prod.fst)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hcc
  case tVar => intros; left; assumption
  case tLoc => intros; left; assumption
  case tApp => intros; left; assumption
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc R hR
    rcases ih₂ hcc.2 R hR with h | h
    · rcases ih₁ hcc.1 R h with h | h
      · exact Or.inl h
      · right; simp only [Expr.boundRegions, Expr.regionBinders, List.map_append, List.mem_append] at h ⊢
        exact Or.inl h
    · right; simp only [Expr.boundRegions, Expr.regionBinders, List.map_append, List.mem_append] at h ⊢
      exact Or.inr h
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc R hR
    obtain ⟨hne, -, hcl⟩ := hcc
    have h0 : 0 < pats.length := List.length_pos_of_ne_nil hne
    rcases ihp ⟨0, h0⟩ (hcl _) R hR with h | h
    · exact Or.inl h
    · right
      simp only [List.mem_map] at h
      obtain ⟨⟨R', b⟩, hb, rfl⟩ := h
      simp only [Expr.boundRegions, Expr.regionBinders, List.mem_map, Pat.mem_listRegionBinders]
      exact ⟨(R', b), ⟨_, List.getElem_mem _, hb⟩, rfl⟩
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R₀ τ e t hA hτ hfresh hN'' hres D ih hcc R hR
    rcases ih hcc R hR with h | h
    · left
      by_cases e' : R = R₀
      · subst e'; rcases hA.2 with ⟨h', -⟩ | ⟨F, L', h', -⟩ <;> simp [h']
      · simpa [AEnv.start, Function.update_of_ne e'] using h
    · right; simpa [Expr.boundRegions, Expr.regionBinders] using h
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc R hR'
    rcases ih hcc R hR' with h | h
    · left
      by_cases e' : R = ρ.region
      · subst e'; simp [hF]
      · simpa [AEnv.set, Function.update_of_ne e'] using h
    · right; simpa [Expr.boundRegions, Expr.regionBinders] using h
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hcc R hR'
    rcases ih hcc R hR' with h | h
    · left
      by_cases e' : R = ρ.region
      · subst e'; simp [hF]
      · simpa [AEnv.set, Function.update_of_ne e'] using h
    · right; simpa [Expr.boundRegions, Expr.regionBinders] using h
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc R hR'
    rcases ih hcc R hR' with h | h
    · left
      by_cases e' : R = ρ.region
      · subst e'; simp [hF]
      · simpa [AEnv.set, Function.update_of_ne e'] using h
    · right; simpa [Expr.boundRegions, Expr.regionBinders] using h
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink hNchain
      hbelow hAentry hUfac hUself hF Dfac Dself ihfac ihself hcc R hR'
    left
    by_cases e' : R = ρ.region
    · subst e'; simp [hF]
    · simpa [AEnv.set, Function.update_of_ne e'] using hR'
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R₀ τ e t hdom hfresh D hne hNR hUR ih hcc R hR
    change ((A''.remove R₀) R).isSome at hR
    have hR₀ : R ≠ R₀ := by rintro rfl; simp [AEnv.remove] at hR
    rw [show (A''.remove R₀) R = A'' R from Function.update_of_ne hR₀ _ _] at hR
    rcases ih hcc R hR with h | h
    · by_cases e' : R = R₀
      · subst e'; right; simp [Expr.boundRegions, Expr.regionBinders]
      · left; simpa [AEnv.insertUnstarted, Function.update_of_ne e'] using h
    · right; simp only [Expr.boundRegions, Expr.regionBinders, List.map_cons, List.mem_cons] at h ⊢
      exact Or.inr h
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc R hR
    rcases ih hcc R hR with h | h
    · exact Or.inl h
    · right; simpa [Pat.regionBinders, Expr.boundRegions] using h

end SoCal
