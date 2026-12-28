/-
lem:claim-site: the shape of a consumable-value removal at
T-DataConstructor.
-/
import SoCal.Results.Nursery

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- The conclusion of lem:claim-site at a T-DataConstructor instance building
`K` at destination `L^ρ'` (`ls` names `L₀ … L_m`, `ls'` the chain locations
`L'₀ … L'_{p-1}`): `l` is exactly one of a factored field (`l` on `L`, at
`ρ'.(K,j)`, `1 ≤ j ≤ m`) or a self-recursive chain location (at `ρ'`, one of
the `L'_t`, a key of the rule's own `C`); the field-link locations
`L_j^{ρ'}` stand at `ρ'`, are in neither set the rule consumes, and leave `N`;
and `L^{ρ'} ∈ N`. Other rules: no content. -/
def ClaimSite (l : Loc) : DNode DD FD → Prop
  | .e _ _ (.tData (C := C) (N := N) (K := K) (L := L) (ρ := ρ) (τ := τ) (τs := τs) (ls := ls)
      (ls' := ls') ..) =>
    Xor (l.atom = L ∧ ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l.pos = ρ.child ⟨K, j⟩)
      (l.pos = ρ ∧ ∃ t, t < τs.length - numFactored τs τ ∧ l = ⟨ls' t, ρ⟩ ∧ (C l).isSome) ∧
    (∀ j, 1 ≤ j → j ≤ numFactored τs τ →
      (⟨ls j, ρ⟩ : Loc).pos = ρ ∧
      (⟨ls j, ρ⟩ : Loc) ∉ {l' : Loc | ∃ j', 1 ≤ j' ∧ j' ≤ numFactored τs τ ∧ l' = ⟨L, ρ.child ⟨K, j'⟩⟩} ∧
      (⟨ls j, ρ⟩ : Loc) ∉ {l' : Loc | ∃ t, t < τs.length - numFactored τs τ ∧ l' = ⟨ls' t, ρ⟩} ∧
      (⟨ls j, ρ⟩ : Loc) ∈ N) ∧
    (⟨L, ρ⟩ : Loc) ∈ N
  | _ => True

private theorem child_ne (ρ : Pos) (κ : Key) : ρ.child κ ≠ ρ := by
  intro h
  have := congrArg (fun p : Pos => p.path.length) h
  simp [Pos.child] at this

/-- lem:claim-site (Shape of a consumable-value removal). If `l` leaves `U` at
a T-DataConstructor instance (in its input `U`, not in its output `U'`), then
`ClaimSite l` holds there. `⊢wfdecl` is not needed and is dropped. -/
theorem lem_claim_site (n : DNode DD FD) (hr : n.rule = .tData) {l : Loc} (hl : l ∈ n.inU)
    (hl' : l ∉ n.outU) : ClaimSite l n := by
  cases n with
  | p Θ J D => cases D; simp [DNode.rule] at hr
  | e Θ J D =>
    cases D with
    | tData Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink hNchain
        hbelow hAentry hUfac hUself hF Dfac Dself =>
      simp only [DNode.inU, DNode.outU, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq,
        Set.mem_singleton_iff, not_or, not_and, not_not] at hl hl'
      have hmf := numFactored_le τs τ
      -- the chain locations are keys of the rule's own `C`
      have hCself : ∀ t, t < τs.length - numFactored τs τ → (C ⟨ls' t, ρ⟩).isSome := by
        intro t ht
        rcases Nat.eq_zero_or_pos t with rfl | ht0
        · rw [htags (by omega)]; rfl
        · rw [hafter t ht0 (by omega)]; rfl
      -- a field link is a different key: `C` holds it in advanceField form
      have hlink_ne : ∀ j, 1 ≤ j → j ≤ numFactored τs τ → ∀ t, t < τs.length - numFactored τs τ →
          ls j ≠ ls' t := by
        intro j hj1 hjm t ht he
        obtain ⟨τj, hτj⟩ : ∃ τj, τs[j - 1]? = some τj :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        have h1 := hfac j hj1 hjm τj hτj
        rw [he] at h1
        rcases Nat.eq_zero_or_pos t with rfl | ht0
        · rw [htags (by omega)] at h1; cases h1
        · rw [hafter t ht0 (by omega)] at h1; cases h1
      refine ⟨?_, fun j hj1 hjm => ⟨rfl, ?_, ?_, hNchain j hj1 hjm⟩, hN⟩
      · -- membership in one of the two removed sets, and not both
        have hcases : (∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨L, ρ.child ⟨K, j⟩⟩) ∨
            (∃ t, t < τs.length - numFactored τs τ ∧ l = ⟨ls' t, ρ⟩) := by
          by_contra hno
          rw [not_or] at hno
          obtain ⟨t, ht, he⟩ := hl'.1 ⟨hl, hno.1⟩
          exact hno.2 ⟨t, ht, he⟩
        rcases hcases with ⟨j, hj1, hjm, rfl⟩ | ⟨t, ht, rfl⟩
        · refine Or.inl ⟨⟨rfl, j, hj1, hjm, rfl⟩, fun h => child_ne ρ _ h.1⟩
        · refine Or.inr ⟨⟨rfl, t, ht, rfl, hCself t ht⟩, fun h => ?_⟩
          obtain ⟨-, j, -, -, hp⟩ := h
          exact child_ne ρ _ hp.symm
      · rintro ⟨j', -, -, he⟩
        exact child_ne ρ _ (congrArg Loc.pos he).symm
      · rintro ⟨t, ht, he⟩
        exact hlink_ne j hj1 hjm t ht (congrArg Loc.atom he)
    | _ => simp [DNode.rule] at hr

end SoCal
