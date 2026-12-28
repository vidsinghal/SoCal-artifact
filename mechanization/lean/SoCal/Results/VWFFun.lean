/-
lem:vwf-fun (Functionality and extension stability of value traversal).
-/
import SoCal.Results.StoreBasics

namespace SoCal

variable {DD : Decls}

/-- Under write-once, the store's tag lookup is single-valued. -/
theorem Holds.unique {S : Store} (hS : WriteOnce S) {ρ : Pos} {i : ℕ} {K₁ K₂ : Con}
    (h₁ : Holds S ρ i K₁) (h₂ : Holds S ρ i K₂) : K₁ = K₂ := by
  obtain ⟨n₁, e₁⟩ := h₁
  obtain ⟨n₂, e₂⟩ := h₂
  have l₁ := (List.getElem?_eq_some_iff.1 e₁).1
  have l₂ := (List.getElem?_eq_some_iff.1 e₂).1
  have m₁ : n₁ < (S.map Prod.fst).length := by simpa using l₁
  have m₂ : n₂ < (S.map Prod.fst).length := by simpa using l₂
  have a₁ : (S.map Prod.fst)[n₁] = ⟨ρ, i⟩ := by
    simp only [List.getElem_map]; rw [List.getElem?_eq_some_iff] at e₁; rw [e₁.2]
  have a₂ : (S.map Prod.fst)[n₂] = ⟨ρ, i⟩ := by
    simp only [List.getElem_map]; rw [List.getElem?_eq_some_iff] at e₂; rw [e₂.2]
  have hn : n₁ = n₂ := (List.Nodup.getElem_inj_iff hS).1 (a₁.trans a₂.symm)
  subst hn
  rw [e₁] at e₂
  simp only [Option.some.injEq, Prod.mk.injEq] at e₂
  exact e₂.2

/-- Part 1, strengthened to derivation identity (the document's own induction
hypothesis): two derivations from one cursor end at one cursor and are one
tree. -/
theorem VWF.unique (hwf : WfDecl DD) {S : Store} (hS : WriteOnce S) {ρ : Pos} {c : Cursor}
    {τ : Ty} {c₁ : Cursor} (D₁ : VWF DD S ρ c τ c₁) :
    ∀ {c₂ : Cursor} (D₂ : VWF DD S ρ c τ c₂), c₁ = c₂ ∧ HEq D₁ D₂ := by
  induction D₁ with
  | data ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self ihfac ihself =>
    intro c₂ D₂
    cases D₂ with
    | data _ _ _ _ K' τs' m' p' d' cj' g' f' hc' hread' hK' hm' hp' hd₀' hcj' fac' hd' hf₀' self' =>
      have e₁ : K = K' := Holds.unique hS hread hread'
      cases e₁
      have e₂ : τs = τs' := (InCtors.unique hwf hK hK').2
      cases e₂
      have e₃ : m = m' := hm.trans hm'.symm
      cases e₃
      have e₄ : p = p' := hp.trans hp'.symm
      cases e₄
      -- the factored stage agrees, field by field
      have hfac : ∀ j (hj : j ≤ m), d ⟨j, by omega⟩ = d' ⟨j, by omega⟩ ∧
          ∀ j' (hj' : j' < j), cj ⟨j', by omega⟩ = cj' ⟨j', by omega⟩ ∧
            g ⟨j', by omega⟩ = g' ⟨j', by omega⟩ := by
        intro j
        induction j with
        | zero => intro _; exact ⟨by show d 0 = d' 0; rw [hd₀, hd₀'], by simp⟩
        | succ j ih =>
          intro hj
          obtain ⟨hdj, hprev⟩ := ih (by omega)
          let jf : Fin m := ⟨j, by omega⟩
          have hc₁ := hcj jf
          have hc₂ := hcj' jf
          have hcs : jf.castSucc = ⟨j, by omega⟩ := rfl
          rw [hcs, hdj] at hc₁
          rw [hcs] at hc₂
          have hcjeq : cj jf = cj' jf := Option.some.inj (hc₁.symm.trans hc₂)
          have hgeq : g jf = g' jf := by
            have D' := fac' jf
            rw [← hcjeq] at D'
            exact (ihfac jf D').1
          refine ⟨?_, ?_⟩
          · have e₁ := hd jf
            have e₂ := hd' jf
            have hsucc : jf.succ = ⟨j + 1, by omega⟩ := rfl
            rw [hsucc, hcs] at e₁ e₂
            rw [e₁, e₂, hdj, hgeq]
          · intro j' hj'
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | rfl
            · exact hprev j' h
            · exact ⟨hcjeq, hgeq⟩
      have hdeq : d = d' := funext fun j => (hfac j.1 (by omega)).1
      have hcjeq : cj = cj' := funext fun j => ((hfac m le_rfl).2 j.1 j.2).1
      have hgeq : g = g' := funext fun j => ((hfac m le_rfl).2 j.1 j.2).2
      subst hdeq hcjeq hgeq
      -- the self-recursive stage agrees, link by link
      have hself : ∀ k (hk : k ≤ p), f ⟨k, by omega⟩ = f' ⟨k, by omega⟩ := by
        intro k
        induction k with
        | zero => intro _; show f 0 = f' 0; rw [hf₀, hf₀']
        | succ k ih =>
          intro hk
          let kf : Fin p := ⟨k, by omega⟩
          have D' := self' kf
          have hcs : kf.castSucc = ⟨k, by omega⟩ := rfl
          have hsucc : kf.succ = ⟨k + 1, by omega⟩ := rfl
          rw [hcs, ← ih (by omega)] at D'
          have := (ihself kf (hcs ▸ D')).1
          rw [hsucc] at this
          exact this
      have hfeq : f = f' := funext fun k => hself k.1 (by omega)
      subst hfeq
      have hfaceq : fac = fac' := funext fun j => eq_of_heq ((ihfac j (fac' j)).2)
      have hselfeq : self = self' := funext fun k => eq_of_heq ((ihself k (self' k)).2)
      subst hfaceq hselfeq
      exact ⟨rfl, HEq.rfl⟩

/-- lem:vwf-fun (1), Functionality: under `⊢data` and write-once, two
traversals from one cursor end at one cursor, and a derivable instance has
exactly one derivation. -/
theorem lem_vwf_fun_functional (hwf : WfDecl DD) {S : Store} (hS : WriteOnce S) {ρ : Pos} {c : Cursor}
    {τ : Ty} {c₁ c₂ : Cursor} (D₁ : VWF DD S ρ c τ c₁) (D₂ : VWF DD S ρ c τ c₂) :
    c₁ = c₂ ∧ ∀ D D' : VWF DD S ρ c τ c₁, D = D' :=
  ⟨(VWF.unique hwf hS D₁ D₂).1, fun D D' => eq_of_heq (VWF.unique hwf hS D D').2⟩

/-- `S'` extends `S` only at addresses `S` leaves unwritten. -/
def ExtendsAtUnwritten (S S' : Store) : Prop := ∃ T, S' = S ++ T ∧ ∀ e ∈ T, e.1 ∉ S.addrs

theorem Holds.extend {S S' : Store} (hext : ∃ T, S' = S ++ T) {ρ : Pos} {i : ℕ} {K : Con}
    (h : Holds S ρ i K) : Holds S' ρ i K := by
  obtain ⟨T, rfl⟩ := hext
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hn).1]; exact hn⟩

/-- The same tree carried to an extension of the store. -/
noncomputable def VWF.extend {S S' : Store} (hext : ∃ T, S' = S ++ T) {ρ : Pos} {c : Cursor} {τ : Ty}
    {c' : Cursor} (D : VWF DD S ρ c τ c') : VWF DD S' ρ c τ c' := by
  induction D with
  | data ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj _ hd hf₀ _ ihfac ihself =>
    exact .data ρ i CF τ K τs m p d cj g f hc (hread.extend hext) hK hm hp hd₀ hcj ihfac hd hf₀
      ihself

/-- lem:vwf-fun (2), Stability under store extension: if `S'` extends `S` only
at addresses `S` leaves unwritten (and satisfies write-once), a traversal at
`S` is one at `S'`, by the same tree. -/
theorem lem_vwf_fun_extend (_hwf : WfDecl DD) {S S' : Store} (hext : ExtendsAtUnwritten S S')
    (_hS' : WriteOnce S') {ρ : Pos} {c : Cursor} {τ : Ty} {c' : Cursor}
    (D : VWF DD S ρ c τ c') : Nonempty (VWF DD S' ρ c τ c') := by
  obtain ⟨T, hT, -⟩ := hext
  exact ⟨D.extend ⟨T, hT⟩⟩

end SoCal
