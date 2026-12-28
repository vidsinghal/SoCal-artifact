/-
lem:allocpos-step: how a step moves the allocated positions.
-/
import SoCal.Results.Nursery

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- Adding one key adds at most the descendant-position set below it. -/
theorem allocPos_update_sub (M : MEnv) (k : Loc) (c : Cursor) :
    AllocPos DD Θ (Function.update M k (some c)) ⊆ AllocPos DD Θ M ∪ keyCone DD Θ k := by
  rintro ρ ⟨Lx, c', π₀, π₁, τR, τ₀, c₀, hc₀, hp, hR, h₀, h₁, hc⟩
  by_cases e : (⟨Lx, ⟨ρ.region, π₀⟩⟩ : Loc) = k
  · subst e
    exact Or.inr ⟨rfl, τR, τ₀, π₁, hR, h₀, h₁, hp⟩
  · rw [Function.update_of_ne e] at hc₀
    exact Or.inl ⟨Lx, c', π₀, π₁, τR, τ₀, c₀, hc₀, hp, hR, h₀, h₁, hc⟩

/-- A map agreeing with `M` on `M`'s keys allocates every position `M` does. -/
theorem allocPos_mono {M M' : MEnv} (h : ∀ l c, M l = some c → M' l = some c) :
    AllocPos DD Θ M ⊆ AllocPos DD Θ M' := by
  rintro ρ ⟨Lx, c', π₀, π₁, τR, τ₀, c₀, hc₀, hp, hR, h₀, h₁, hc⟩
  exact ⟨Lx, c', π₀, π₁, τR, τ₀, c₀, h _ _ hc₀, hp, hR, h₀, h₁, hc⟩

theorem MEnv.extendList_of_not_mem (M : MEnv) (es : List (Loc × Cursor)) {l : Loc}
    (hl : l ∉ es.map Prod.fst) : M.extendList es l = M l := by
  induction es generalizing M with
  | nil => rfl
  | cons p es ih =>
    obtain ⟨k, c⟩ := p
    simp only [List.map_cons, List.mem_cons, not_or] at hl
    simp only [MEnv.extendList]
    rw [ih _ hl.2, Function.update_of_ne hl.1]

theorem allocPos_extendList_sub (M : MEnv) (es : List (Loc × Cursor)) :
    AllocPos DD Θ (M.extendList es) ⊆ AllocPos DD Θ M ∪ {ρ | ∃ p ∈ es, ρ ∈ keyCone DD Θ p.1} := by
  induction es generalizing M with
  | nil => simp [MEnv.extendList]
  | cons p es ih =>
    obtain ⟨k, c⟩ := p
    intro ρ hρ
    rcases ih _ hρ with h | ⟨p, hp, h⟩
    · rcases allocPos_update_sub M k c h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨(k, c), List.mem_cons_self .., h⟩
    · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, h⟩

/-- Below a position `M` resolves some location at, every descendant position
is allocated. -/
theorem keyCone_sub_of_mres {M : MEnv} (hM : MEnv.WF DD Θ M) {L' : Atom} {ρ : Pos} {c : Cursor}
    (h : MRes DD Θ M ⟨L', ρ⟩ c) (a : Atom) : keyCone DD Θ ⟨a, ρ⟩ ⊆ AllocPos DD Θ M := by
  rintro ρ' ⟨hreg, τR, τ₀, π₁, hR, h₀, h₁, hp⟩
  have hcur := MRes.isCursor hM h hR h₀
  obtain ⟨τ₁, hτ₁⟩ := h₁.typeAt
  obtain ⟨c', hc', -⟩ := hcur.proj hτ₁
  have hm := MRes.extend h hR h₀ h₁ hc'
  have e : ρ' = ρ.extend π₁ := by
    cases ρ'; simp only at hreg hp; simp [Pos.extend, hreg, hp]
  exact e ▸ ⟨L', c', hm⟩

/-- A key whose atom `M` does not carry is not one of `M`'s keys. -/
theorem MEnv.none_of_atom {M : MEnv} {l : Loc} (h : l.atom ∉ M.atoms) : M l = none := by
  cases hl : M l with
  | none => rfl
  | some c => exact absurd ⟨l, by simp [hl], rfl⟩ h

theorem Cursor.sub_isSome_of_proj {c c' : Cursor} {κ : Key} (h : c.proj [κ] = some c') :
    (c.sub κ).isSome := by
  obtain ⟨i, s⟩ := c
  simp only [Cursor.proj_cons, Cursor.sub] at h ⊢
  cases hs : s κ with
  | none => rw [hs] at h; simp at h
  | some _ => rfl

theorem Cursor.sub_replace_ne (c g : Cursor) {κ κ' : Key} (h : κ ≠ κ') :
    (c.replace κ' g).sub κ = c.sub κ := by
  obtain ⟨i, s⟩ := c
  simp [Cursor.replace, Cursor.sub, Function.update_of_ne h]

/-- The keys a cursor vector carries, followed through D-Case's (and VWF-Data's)
replacements: `d₀ = c` and `d_{j+1} = d_j[(K,j+1) := g_j]`, each replaced key
one `d_j` already carries. -/
theorem case_keys {m : ℕ} {K : Con} {i : ℕ} {CF : Key → Option Cursor} {d : Fin (m + 1) → Cursor}
    {cj g : Fin m → Cursor} (hd₀ : d 0 = .mk i CF)
    (hcj : ∀ j : Fin m, (d j.castSucc).proj [⟨K, j.1 + 1⟩] = some (cj j))
    (hd : ∀ j : Fin m, d j.succ = (d j.castSucc).replace ⟨K, j.1 + 1⟩ (g j)) :
    ∀ n (hn : n < m + 1) κ, ((d ⟨n, hn⟩).sub κ).isSome → (CF κ).isSome := by
  intro n
  induction n with
  | zero =>
    intro hn κ h
    have e : (⟨0, hn⟩ : Fin (m + 1)) = 0 := rfl
    rw [e, hd₀] at h
    exact h
  | succ n ih =>
    intro hn κ h
    have hn' : n < m := by omega
    have e : (⟨n + 1, hn⟩ : Fin (m + 1)) = (⟨n, hn'⟩ : Fin m).succ := rfl
    rw [e, hd] at h
    have e' : (⟨n, hn'⟩ : Fin m).castSucc = ⟨n, by omega⟩ := rfl
    rw [e'] at h
    by_cases eκ : κ = ⟨K, n + 1⟩
    · subst eκ
      have := hcj ⟨n, hn'⟩
      rw [e'] at this
      exact ih _ _ (Cursor.sub_isSome_of_proj this)
    · rw [Cursor.sub_replace_ne _ _ eκ] at h
      exact ih (by omega) κ h

/-- The four rules that bind their new key at a position `M` already resolves
leave the allocated positions alone. -/
theorem allocPos_update_eq {M : MEnv} (hM : MEnv.WF DD Θ M) {L' Lf : Atom} {ρ : Pos} {c : Cursor}
    (hc : MRes DD Θ M ⟨L', ρ⟩ c) (hfr : Lf ∉ M.atoms) (c' : Cursor) :
    AllocPos DD Θ (Function.update M ⟨Lf, ρ⟩ (some c')) = AllocPos DD Θ M := by
  refine Set.Subset.antisymm (fun ρ' h => ?_) (allocPos_mono fun l c₀ h => ?_)
  · rcases allocPos_update_sub M _ c' h with h | h
    exacts [h, keyCone_sub_of_mres hM hc Lf h]
  · have hne : l ≠ ⟨Lf, ρ⟩ := by
      rintro rfl; exact hfr ⟨⟨Lf, ρ⟩, by simp [h], rfl⟩
    rw [Function.update_of_ne hne, h]

/-- The item of def:allocwf this lemma reads: `M` resolves nothing in an
unstarted region's family (awf:unstarted). -/
def AwfUnstarted (A : AEnv) (M : MEnv) : Prop :=
  ∀ R, A R = some .unstarted → ∀ Lx π, RegPath DD Θ R π → ¬ MDef DD Θ M ⟨Lx, ⟨R, π⟩⟩

/-- lem:allocpos-step (How a step moves the allocated positions). Let `M` be of
its sort (`MEnv.WF`), and let a basic contraction extend `M` to `M'`.
(1) At D-LetLoc-Start at `R` with `τ`, where `A(R.ε) = φ` and item
awf:unstarted holds, `AllocatedPositions(M') = AllocatedPositions(M) ∪
{R.π | π ∈ paths(τ)}`, the two disjoint. (2–5) At D-LetLoc-Advance-Field,
-Advance-Tags, -After and D-Case, `AllocatedPositions(M') =
AllocatedPositions(M)`. -/
theorem lem_allocpos_step {M : MEnv} (hM : MEnv.WF DD Θ M) {whole : Expr} {S : Store} {r : Expr}
    {Θ' : Theta} {S' : Store} {M' : MEnv} {r' : Expr} (B : BStep DD FD whole Θ S M r Θ' S' M' r') :
    (∀ L R τ e, r = .letloc (Loc.root L R) (.start R τ) e →
      Θ' = Θ ∧ ∀ A : AEnv, AObs DD Θ A ⟨R, []⟩ .phi → AwfUnstarted (DD := DD) (Θ := Θ) A M →
        AllocPos DD Θ M' = AllocPos DD Θ M ∪ {ρ | ρ.region = R ∧ PathOf DD τ ρ.path} ∧
        Disjoint (AllocPos DD Θ M) {ρ | ρ.region = R ∧ PathOf DD τ ρ.path}) ∧
    (((∃ l le e, r = .letloc l le e ∧ ∀ R τ, le ≠ .start R τ) ∨ ∃ v pats, r = .case v pats) →
      Θ' = Θ ∧ AllocPos DD Θ M' = AllocPos DD Θ M) := by
  cases B with
  | letVal => exact ⟨fun _ _ _ _ h => (by cases h), fun h => (by rcases h with ⟨_, _, _, h, -⟩ | ⟨_, _, h⟩ <;> cases h)⟩
  | letRegion => exact ⟨fun _ _ _ _ h => (by cases h), fun h => (by rcases h with ⟨_, _, _, h, -⟩ | ⟨_, _, h⟩ <;> cases h)⟩
  | dataCon => exact ⟨fun _ _ _ _ h => (by cases h), fun h => (by rcases h with ⟨_, _, _, h, -⟩ | ⟨_, _, h⟩ <;> cases h)⟩
  | app => exact ⟨fun _ _ _ _ h => (by cases h), fun h => (by rcases h with ⟨_, _, _, h, -⟩ | ⟨_, _, h⟩ <;> cases h)⟩
  | letLocStart L R τ e Lf c hτ hc hfresh =>
    refine ⟨fun L₁ R₁ τ₁ e₁ h => ?_, fun h => ?_⟩
    · simp only [Expr.letloc.injEq, LocExpr.start.injEq, Loc.root, Loc.mk.injEq, Pos.mk.injEq] at h
      obtain ⟨⟨-, rfl, -⟩, ⟨-, rfl⟩, -⟩ := h
      refine ⟨rfl, fun A hA hun => ⟨?_, ?_⟩⟩
      · refine Set.Subset.antisymm (fun ρ h => ?_) (Set.union_subset (allocPos_mono fun l c₀ h => ?_) ?_)
        · rcases allocPos_update_sub M _ c h with h | ⟨hreg, τR, τ₀, π₁, hR, h₀, h₁, hp⟩
          · exact Or.inl h
          · simp only [Loc.root] at hreg hR h₀ hp
            rw [hτ] at hR; cases hR
            cases h₀
            exact Or.inr ⟨hreg, by rw [hp]; simpa using h₁⟩
        · have hne : l ≠ Loc.root Lf R := by
            rintro rfl; exact hfresh.1 ⟨Loc.root Lf R, by simp [h], rfl⟩
          rw [Function.update_of_ne hne, h]
        · rintro ρ ⟨hreg, hp⟩
          obtain ⟨τ₁, hτ₁⟩ := hp.typeAt
          obtain ⟨c', hc', -⟩ := hc.isCursor.proj hτ₁
          refine ⟨Lf, c', [], ρ.path, τ, τ, c, ?_, by simp, hreg ▸ hτ, .nil _, hp, hc'⟩
          simp [hreg, Loc.root]
      · rw [Set.disjoint_left]
        rintro ρ ⟨Lx, hm⟩ ⟨hreg, hp⟩
        have hun' : A R = some .unstarted := by
          rcases hA.2 with ⟨h, -⟩ | ⟨F, L, -, -, h⟩
          exacts [h, by cases h]
        have e : ρ = ⟨R, ρ.path⟩ := by cases ρ; simp_all
        exact hun R hun' Lx ρ.path ⟨τ, hτ, hp⟩ (e ▸ hm)
    · rcases h with ⟨l, le, e₁, h, hle⟩ | ⟨_, _, h⟩
      · simp only [Expr.letloc.injEq] at h
        exact absurd h.2.1.symm (hle _ _)
      · cases h
  | letLocTags L L' ρ K e Lf c hc hfresh =>
    exact ⟨fun _ _ _ _ h => by simp at h, fun _ => ⟨rfl, allocPos_update_eq hM hc hfresh.1 _⟩⟩
  | letLocField L L' L₀ ρ K j τ' e Lf c cK g hc hcK D hfresh =>
    exact ⟨fun _ _ _ _ h => by simp at h, fun _ => ⟨rfl, allocPos_update_eq hM hc hfresh.1 _⟩⟩
  | letLocAfter L L' ρ τ' e Lf c c' hc D hfresh =>
    exact ⟨fun _ _ _ _ h => by simp at h, fun _ => ⟨rfl, allocPos_update_eq hM hc hfresh.1 _⟩⟩
  | case ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs hc hread hK hpat _huniq hn _hbty hm hp hd₀ hcj fac hd hf₀
      self hLfs hLnd hfresh =>
    refine ⟨fun _ _ _ _ h => (by cases h), fun _ => ⟨rfl, ?_⟩⟩
    obtain ⟨τR, τs₀, hR, hτs₀⟩ := hc.posTy
    have hcur := MRes.isCursor hM hc hR hτs₀
    -- the position each new key stands at is resolved by `M`
    have hkey : ∀ h, ∃ L c₁, MRes DD Θ M ⟨L, casePos ls.pos K m h⟩ c₁ := by
      intro h
      unfold casePos
      split_ifs with hh
      · have hk : (CF ⟨K, h + 1⟩).isSome := case_keys (g := g) hd₀ hcj hd h (by omega) ⟨K, h + 1⟩
          (Cursor.sub_isSome_of_proj (hcj ⟨h, hh⟩))
        obtain ⟨c₁, hc₁⟩ := Option.isSome_iff_exists.1 hk
        cases hcur with
        | mk _ _ _ fty hdom hty _ =>
          have hpath : PathOf DD τs₀ [⟨K, h + 1⟩] :=
            .cons _ _ _ _ ((hdom _).1 hk) (hty _ _ hc₁) (.nil _)
          refine ⟨ls.atom, c₁, ?_⟩
          have := MRes.extend hc hR hτs₀ hpath (c' := c₁) (by simp [Cursor.proj_cons, hc₁, Cursor.proj_nil])
          simpa [Pos.extend, Pos.child] using this
      · exact ⟨ls.atom, _, hc⟩
    refine Set.Subset.antisymm (fun ρ' h => ?_) (allocPos_mono fun l c₀ h => ?_)
    · rcases allocPos_extendList_sub M _ h with h | ⟨q, hq, h⟩
      · exact h
      · simp only [List.mem_map, List.mem_range] at hq
        obtain ⟨hh, -, rfl⟩ := hq
        obtain ⟨L, c₁, hm⟩ := hkey hh
        exact keyCone_sub_of_mres hM hm _ h
    · rw [MEnv.extendList_of_not_mem]
      · exact h
      · intro hmem
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hmem
        obtain ⟨hh, hlt, rfl⟩ := List.mem_map.1 ha
        rw [List.mem_range] at hlt
        refine (hfresh _ ?_).1 ⟨_, Option.isSome_iff_exists.2 ⟨c₀, h⟩, rfl⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact List.getElem_mem _

end SoCal
