/-
Store-level structural results: lem:allocpos-cone, lem:logview,
lem:step-appends, lem:unstarted-empty, lem:entry-unwritten, lem:disjoint,
lem:pinned, lem:env-in-config.
-/
import SoCal.Results.SyntaxFacts

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### lem:allocpos-cone -/

/-- The descendant-position set below a key `L^{R.π₀}` of `M`. -/
def keyCone (DD : Decls) (Θ : Theta) (l : Loc) : Set Pos :=
  {ρ | ρ.region = l.pos.region ∧ ∃ τR τ₀ π₁, Θ l.pos.region = some τR ∧
    TypeAt DD τR l.pos.path τ₀ ∧ PathOf DD τ₀ π₁ ∧ ρ.path = l.pos.path ++ π₁}

/-- lem:allocpos-cone. `AllocatedPositions(M)` is the union, over `M`'s explicit
keys, of the descendant-position set below each. Consequently it is monotone
in `M`'s keys, reads the keys' positions and `Θ` alone (no cursor value: two
well-formed maps whose keys stand at the same positions have the same set,
the fourth conjunct), and the descendant-position
set below a position of one such set is contained in it. (`M` is a location map of the grammar's sort, whose cursors are typed at
their positions; that is what makes every projection the union names exist.) -/
theorem lem_allocpos_cone {M : MEnv} (hM : MEnv.WF DD Θ M) :
    AllocPos DD Θ M = {ρ | ∃ l, (M l).isSome ∧ ρ ∈ keyCone DD Θ l} ∧
    (∀ M' : MEnv, MEnv.WF DD Θ M' → (∀ l, (M l).isSome → (M' l).isSome) →
      AllocPos DD Θ M ⊆ AllocPos DD Θ M') ∧
    (∀ l ρ, ρ ∈ keyCone DD Θ l → ∀ ρ', (ρ' ∈ keyCone DD Θ ⟨l.atom, ρ⟩) → ρ' ∈ keyCone DD Θ l) ∧
    (∀ M' : MEnv, MEnv.WF DD Θ M' →
      (∀ ρ, (∃ l, (M l).isSome ∧ l.pos = ρ) ↔ (∃ l, (M' l).isSome ∧ l.pos = ρ)) →
      AllocPos DD Θ M = AllocPos DD Θ M') := by
  -- the displayed equality, at any well-formed map
  have heq : ∀ M' : MEnv, MEnv.WF DD Θ M' →
      AllocPos DD Θ M' = {ρ | ∃ l, (M' l).isSome ∧ ρ ∈ keyCone DD Θ l} := by
    intro M' hM'
    ext ρ
    constructor
    · rintro ⟨Lx, c, π₀, π₁, τR, τ₀, c₀, hc₀, hp, hR, h₀, h₁, -⟩
      refine ⟨⟨Lx, ⟨ρ.region, π₀⟩⟩, by simp [hc₀], rfl, τR, τ₀, π₁, hR, h₀, h₁, hp⟩
    · rintro ⟨l, hl, hreg, τR, τ₀, π₁, hR, h₀, h₁, hp⟩
      obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.1 hl
      obtain ⟨τR', τ', hR', hτ', hcur⟩ := hM'.2.1 l c₀ hc₀
      rw [hR] at hR'
      cases hR'
      have hτeq := hτ'.functional h₀
      subst τ'
      obtain ⟨τ₁, hτ₁⟩ := h₁.typeAt
      obtain ⟨c, hc, -⟩ := hcur.proj hτ₁
      refine ⟨l.atom, c, l.pos.path, π₁, τR, τ₀, c₀, ?_, hp, hreg ▸ hR, h₀, h₁, hc⟩
      show M' ⟨l.atom, ⟨ρ.region, l.pos.path⟩⟩ = some c₀
      rw [hreg]
      exact hc₀
  refine ⟨heq M hM, ?_, ?_, fun M' hM' hkeys => ?_⟩
  rotate_left 2
  · -- the keys' positions and `Θ` alone: `keyCone` reads a key's position only
    rw [heq M hM, heq M' hM']
    ext ρ
    constructor
    · rintro ⟨l, hl, hk⟩
      obtain ⟨l', hl', he⟩ := (hkeys l.pos).1 ⟨l, hl, rfl⟩
      exact ⟨l', hl', by rw [show keyCone DD Θ l' = keyCone DD Θ l by simp [keyCone, he]]; exact hk⟩
    · rintro ⟨l, hl, hk⟩
      obtain ⟨l', hl', he⟩ := (hkeys l.pos).2 ⟨l, hl, rfl⟩
      exact ⟨l', hl', by rw [show keyCone DD Θ l' = keyCone DD Θ l by simp [keyCone, he]]; exact hk⟩
  · intro M' hM' hsub ρ hρ
    rw [heq M hM] at hρ
    rw [heq M' hM']
    obtain ⟨l, hl, hk⟩ := hρ
    exact ⟨l, hsub l hl, hk⟩
  · rintro l ρ ⟨hreg, τR, τ₀, π₁, hR, h₀, h₁, hp⟩ ρ' ⟨hreg', τR', τ₁, π₂, hR', h₁', h₂, hp'⟩
    simp only at hreg' hR' h₁' hp'
    rw [hreg] at hR'
    rw [hR] at hR'
    cases hR'
    rw [hp] at h₁'
    have hτ := (h₀.append π₁ τ₁).1 h₁'
    refine ⟨hreg'.trans hreg, τR, τ₀, π₁ ++ π₂, hR, h₀, PathOf.append hτ h₂, ?_⟩
    rw [hp', hp, List.append_assoc]

/-! ### lem:logview -/

/-- lem:logview (Reading the store log), at `S : WriteLog(AllocatedPositions(M))`. -/
theorem lem_logview {M : MEnv} {S : Store} (hS : WriteLog (AllocPos DD Θ M) S) :
    -- 1. events stand at allocated positions
    (∀ e ∈ S, e.1.pos ∈ AllocPos DD Θ M) ∧
    -- 2. no address is written twice; stamps and tags are single-valued; the
    -- stamp is defined exactly on `addrs(S)` (a function on it)
    (S.map Prod.fst).Nodup ∧
    (∀ a n₁ n₂, Stamp S a n₁ → Stamp S a n₂ → n₁ = n₂) ∧
    (∀ a, a ∈ S.addrs ↔ ∃ n, Stamp S a n) ∧
    (∀ ρ i K₁ K₂, Holds S ρ i K₁ → Holds S ρ i K₂ → K₁ = K₂) ∧
    -- 3. stamps are sequence ranks
    (∀ a₁ a₂ n, Stamp S a₁ n → Stamp S a₂ n → a₁ = a₂) ∧
    (∀ n, n < S.length ↔ ∃ a, Stamp S a n) ∧
    -- 4. append adds the last rank and disturbs no earlier one
    (∀ a K, Stamp (S ++ [(a, K)]) a S.length ∧
      (∀ a' n, Stamp S a' n → Stamp (S ++ [(a, K)]) a' n) ∧
      (S ++ [(a, K)]).addrs = S.addrs ∪ {a} ∧ (S ++ [(a, K)]).length = S.length + 1) ∧
    -- 5. widening the allocated positions disturbs nothing (the other readings
    -- of the store take no location map)
    (∀ M' : MEnv, AllocPos DD Θ M ⊆ AllocPos DD Θ M' → WriteLog (AllocPos DD Θ M') S) := by
  obtain ⟨hpos, hnd⟩ := hS
  have stamp_inj : ∀ a n₁ n₂, Stamp S a n₁ → Stamp S a n₂ → n₁ = n₂ := by
    rintro a n₁ n₂ ⟨K₁, h₁⟩ ⟨K₂, h₂⟩
    have l₁ := (List.getElem?_eq_some_iff.1 h₁).1
    have l₂ := (List.getElem?_eq_some_iff.1 h₂).1
    have m₁ : n₁ < (S.map Prod.fst).length := by simpa using l₁
    have m₂ : n₂ < (S.map Prod.fst).length := by simpa using l₂
    have e₁ : (S.map Prod.fst)[n₁] = a := by
      simp only [List.getElem_map]; rw [List.getElem?_eq_some_iff] at h₁; rw [h₁.2]
    have e₂ : (S.map Prod.fst)[n₂] = a := by
      simp only [List.getElem_map]; rw [List.getElem?_eq_some_iff] at h₂; rw [h₂.2]
    exact (List.Nodup.getElem_inj_iff hnd).1 (e₁.trans e₂.symm)
  refine ⟨hpos, hnd, stamp_inj, fun a => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨K, hK⟩
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hK
      exact ⟨n, K, hn⟩
    · rintro ⟨n, K, hn⟩
      exact ⟨K, List.mem_of_getElem? hn⟩
  · rintro ρ i K₁ K₂ ⟨n₁, h₁⟩ ⟨n₂, h₂⟩
    have := stamp_inj _ n₁ n₂ ⟨K₁, h₁⟩ ⟨K₂, h₂⟩
    subst this
    rw [h₁] at h₂
    simp at h₂
    exact h₂
  · rintro a₁ a₂ n ⟨K₁, h₁⟩ ⟨K₂, h₂⟩
    rw [h₁] at h₂
    simp at h₂
    exact h₂.1
  · intro n
    constructor
    · intro hn
      exact ⟨S[n].1, S[n].2, by simp [List.getElem?_eq_getElem hn]⟩
    · rintro ⟨a, K, h⟩
      exact (List.getElem?_eq_some_iff.1 h).1
  · intro a K
    refine ⟨⟨K, by simp⟩, ?_, ?_, by simp⟩
    · rintro a' n ⟨K', h⟩
      exact ⟨K', by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h⟩
    · ext a'
      simp only [Store.addrs, List.mem_append, List.mem_singleton, Prod.mk.injEq, Set.mem_union,
        Set.mem_setOf_eq]
      constructor
      · rintro ⟨K', h | ⟨rfl, -⟩⟩
        · exact Or.inl ⟨K', h⟩
        · exact Or.inr rfl
      · rintro (⟨K', h⟩ | rfl)
        · exact ⟨K', Or.inl h⟩
        · exact ⟨K, Or.inr ⟨rfl, rfl⟩⟩
  · intro M' hsub
    exact ⟨fun e he => hsub (hpos e he), hnd⟩

/-! ### lem:step-appends -/

theorem BStep.appends {W : Expr} {Θ₀ : Theta} {S : Store} {M : MEnv} {r : Expr} {Θ₁ : Theta}
    {S₁ : Store} {M₁ : MEnv} {r₁ : Expr} (B : BStep DD FD W Θ₀ S M r Θ₁ S₁ M₁ r₁) :
    ∃ T : Store, S₁ = S ++ T ∧ T.length ≤ 1 := by
  cases B with
  | dataCon => exact ⟨[_], rfl, by simp⟩
  | _ => exact ⟨[], by simp, by simp⟩

/-- lem:step-appends. A reduction appends at most one event: `S` is an initial
segment of `S''`, and `S''` has at most one event `S` lacks. -/
theorem lem_step_appends {Θ₀ : Theta} {S : Store} {M : MEnv} {e : Expr} {Θ₁ : Theta}
    {S'' : Store} {M'' : MEnv} {e'' : Expr} (st : Step DD FD Θ₀ S M e Θ₁ S'' M'' e'') :
    ∃ T : Store, S'' = S ++ T ∧ T.length ≤ 1 := by
  cases st with
  | ctx E _ _ _ r _ _ _ r' B => exact B.appends
  | ctxFresh E _ _ _ r _ _ _ r' B => cases B <;> exact ⟨[], by simp, by simp⟩

/-! ### lem:unstarted-empty -/

/-- lem:unstarted-empty (A region with no resolved location carries no member).
With clauses 4 and 5(a), a region at which `M` resolves nothing holds no member
of `N` and none of `U`. In particular, under `⊢data` and store
well-formedness, an unstarted key of `A` is such a region, and `A` observes
`φ` at every path of its family. -/
theorem lem_unstarted_empty {S : Store} {M : MEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} (_hlog : WriteLog (AllocPos DD Θ M) S)
    (hnur : SWFNursery DD Θ N M S) (hwalk : SWFClaimsWalk DD Θ Sg C A N U M S) (R : Region)
    (hR : ∀ Lx π, RegPath DD Θ R π → ¬ MDef DD Θ M ⟨Lx, ⟨R, π⟩⟩) :
    (∀ l ∈ N, ¬ (l.pos.region = R ∧ RegPath DD Θ R l.pos.path)) ∧
    (∀ l ∈ U, ¬ (l.pos.region = R ∧ RegPath DD Θ R l.pos.path)) := by
  constructor
  · rintro l hl ⟨rfl, hp⟩
    obtain ⟨c, hc, -⟩ := hnur l hl
    exact hR l.atom l.pos.path hp ⟨c, hc⟩
  · rintro l hl ⟨rfl, hp⟩
    obtain ⟨c, hc, -⟩ := hwalk l hl
    exact hR l.atom l.pos.path hp ⟨c, hc⟩

/-- lem:unstarted-empty, "in particular". -/
theorem lem_unstarted_empty_unstarted {S : Store} {M : MEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} (_hwf : WfDecl DD) (hswf : StoreWF DD Θ Sg C A N U M S) {R : Region}
    (hA : A R = some .unstarted) :
    (∀ Lx π, RegPath DD Θ R π → ¬ MDef DD Θ M ⟨Lx, ⟨R, π⟩⟩) ∧
    (∀ π, RegPath DD Θ R π → AObs DD Θ A ⟨R, π⟩ .phi) := by
  refine ⟨fun Lx π hπ => hswf.allocation.1 R hA Lx π hπ, fun π hπ => ⟨hπ, Or.inl ⟨hA, rfl⟩⟩⟩

/-! ### lem:entry-unwritten -/

/-- lem:entry-unwritten (Pending allocation entry is unwritten). -/
theorem lem_entry_unwritten {S : Store} {M : MEnv} {A : AEnv} {N : LocSet}
    (hnur : SWFNursery DD Θ N M S) {ρ : Pos} {Lx : Atom}
    (_hA : AObs DD Θ A ρ (.loc ⟨Lx, ρ⟩)) (hN : (⟨Lx, ρ⟩ : Loc) ∈ N) :
    ∃ c, MRes DD Θ M ⟨Lx, ρ⟩ c ∧ (⟨ρ, c.idx⟩ : Addr) ∉ S.addrs := by
  obtain ⟨c, hc, hni⟩ := hnur _ hN
  exact ⟨c, hc, hni⟩

/-! ### lem:disjoint -/

/-- lem:disjoint (Complete and pending locations are disjoint). With
write-once, clauses 1 and 4, and `M` a location map: `Σ ∩ N = ∅`. -/
theorem lem_disjoint {S : Store} {M : MEnv} (hM : MEnv.WF DD Θ M) (_hS : WriteOnce S)
    {Sg N : LocSet} (hcomp : SWFComplete DD Θ Sg M S) (hnur : SWFNursery DD Θ N M S) :
    Sg ∩ N = ∅ := by
  ext l
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hS hN
  obtain ⟨-, τ, c, c', -, hc, ⟨D⟩⟩ := hcomp l hS
  obtain ⟨c₁, hc₁, hni⟩ := hnur l hN
  obtain rfl := MRes.functional hM hc hc₁
  cases D with
  | data _ i _ _ K _ _ _ _ _ _ _ _ hread =>
    obtain ⟨n, hn⟩ := hread
    exact hni ⟨K, List.mem_of_getElem? hn⟩

/-! ### lem:pinned -/

/-- lem:pinned (An atom already present in the static environments cannot be
rebound). A `letloc` rule concluding at `Γ;Σ;C;A;N;U` binds an atom fresh for
all six: so if a location on it occurs in any of them, no instance of the rule
concludes there. -/
theorem lem_pinned {J : Judg} (D : HasType DD FD Θ J) {l : Loc} {le : LocExpr} {e : Expr}
    (h : J.e = .letloc l le e) : AtomFreshEnvs l.atom J.Γ J.Sg J.C J.A J.N J.U := by
  cases D with
  | tStart _ _ _ _ _ _ _ _ _ L R τ _ _ _ _ hfresh =>
    simp only [Expr.letloc.injEq] at h; rw [← h.1]; exact hfresh
  | tAdvTags _ _ _ _ _ _ _ _ _ L L' L₀ ρ K τR τp τs F _ _ _ _ _ _ _ _ _ _ _ hfresh =>
    simp only [Expr.letloc.injEq] at h; rw [← h.1]; exact hfresh
  | tAdvField _ _ _ _ _ _ _ _ _ L L' L₀ ρ K j τ' F _ _ _ _ _ _ _ _ hfresh =>
    simp only [Expr.letloc.injEq] at h; rw [← h.1]; exact hfresh
  | tAfter _ _ _ _ _ _ _ _ _ L L' ρ τR τ' F _ _ _ _ _ _ _ _ _ _ hfresh =>
    simp only [Expr.letloc.injEq] at h; rw [← h.1]; exact hfresh
  | _ => simp_all

/-! ### lem:env-in-config -/

/-- lem:env-in-config (Freshness and environment-name containment). Under
environment-name containment for `S;M;e`, a name fresh for the configuration
(fresh for `S`, `M`, `e` and `fd⃗`) occurs in none of the six environments,
and a set of entries built from such names avoids `e`. -/
theorem lem_env_in_config {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {S : Store} {M : MEnv} {e : Expr} (hg : Grounded FD Γ Sg C A N U M e) :
    (∀ a, FreshAtomDyn FD M e a → AtomFreshEnvs a Γ Sg C A N U) ∧
    (∀ R, (R ∉ S.regions ∧ R ∉ MEnv.regions M ∧ R ∉ e.regions ∧ R ∉ funsRegions FD) →
      RegionFreshEnvs R Γ Sg C A N U) ∧
    (∀ (as : Set Atom) (rs : Set Region), (∀ a ∈ as, FreshAtomDyn FD M e a) →
      (∀ R ∈ rs, R ∉ S.regions ∧ R ∉ MEnv.regions M ∧ R ∉ e.regions ∧ R ∉ funsRegions FD) →
      AvoidsNames as rs e) := by
  obtain ⟨ha, hr⟩ := hg
  refine ⟨?_, ?_, ?_⟩
  · rintro a ⟨hM, he, hF⟩
    have key : a ∉ Γ.atoms ∪ LocSet.atoms Sg ∪ C.atoms ∪ A.atoms ∪ LocSet.atoms N ∪ LocSet.atoms U :=
      fun h => by
        rcases ha h with (h | h) | h
        · exact hM h
        · exact he h
        · exact hF h
    simp only [Set.mem_union, not_or] at key
    exact ⟨key.1.1.1.1.1, key.1.1.1.1.2, key.1.1.1.2, key.1.1.2, key.1.2, key.2⟩
  · rintro R ⟨-, hM, he, hF⟩
    have key : R ∉ Γ.regions ∪ LocSet.regions Sg ∪ C.regions ∪ A.regionsOcc ∪ LocSet.regions N ∪
        LocSet.regions U :=
      fun h => by
        rcases hr h with (h | h) | h
        · exact hM h
        · exact he h
        · exact hF h
    simp only [Set.mem_union, not_or] at key
    exact ⟨key.1.1.1.1.1, key.1.1.1.1.2, key.1.1.1.2, key.1.1.2, key.1.2, key.2⟩
  · intro as rs has hrs
    refine ⟨fun a ha' hb => (has a ha').2.1 ?_, fun R hR hb => (hrs R hR).2.2.1 ?_⟩
    · exact Expr.atomBinders_mem_atoms hb
    · exact Expr.regionBinders_mem_regions hb

end SoCal
