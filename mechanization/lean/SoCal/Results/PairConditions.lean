/-
lem:pair-conditions (Origins of output pending locations).
-/
import SoCal.Results.PendingOut
import SoCal.Results.FreshenScope
import SoCal.Results.StoreBasics

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- An atom a binder of `e` binds occurs in `e`. -/
theorem Expr.bound_mem_atoms {e : Expr} {a : Atom} (h : a ∈ e.atomBinders.map Prod.fst) :
    a ∈ e.atoms := by
  obtain ⟨ab, hab, rfl⟩ := List.mem_map.1 h
  have := Expr.count_atomBinder e ab.1 ab.2 hab
  exact List.count_pos_iff.1 (by omega)

/-- lem:pair-conditions, item 1. In a clause-complete derivation of
`Γ;Σ;C;A;N;U ⊢ A_o;N_o;U_o; e : τ̂`, every location of `N_o` is one `N` holds or
stands on an atom a binder of `e` binds (for a `letloc`, the location the rule
added); consequently, when the six environments satisfy environment-name
containment for `S;M;e`, an atom fresh for the configuration supports no
location of `N_o`. (Binder uniqueness and scope discipline are not needed for
this item.) -/
theorem lem_pair_conditions_census {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) :
    (∀ l ∈ J.N', l ∈ J.N ∨ l.atom ∈ J.e.atomBinders.map Prod.fst) ∧
    ∀ (M : MEnv), Grounded FD J.Γ J.Sg J.C J.A J.N J.U M J.e →
      ∀ a, FreshAtomDyn FD M J.e a → ∀ l ∈ J.N', l.atom ≠ a := by
  refine ⟨D.pendingCensus hcc, fun M hg a ha l hl h => ?_⟩
  have hf := (lem_env_in_config (S := []) hg).1 a ha
  rcases D.pendingCensus hcc l hl with h' | h'
  · exact hf.2.2.2.2.1 (h ▸ LocSet.mem_atoms h')
  · exact ha.2.1 (h ▸ Expr.bound_mem_atoms h')

/-- lem:pair-conditions, items 2 and 3, read at T-Let's premises: with `N₁` the
first premise's output pending-location set (the second premise's input) and
`N_o` the second premise's output, clause-complete, and the whole
`let x : τ̂' = e₁ in e₂` satisfying def:singlybound:
(2) every location of `N_o` on an atom `e₁` binds is in `N₁` (uniqueness);
(3) every location of `N_o` on an atom occurring in `e₁` is in `N₁` (scope). Item 3
is stated for every atom occurring in `e₁`, of which the output atom of an
application standing in `e₁` is one: a stronger statement. -/
theorem lem_pair_conditions_let {x : Var} {t₁ : LTy} {e₁ e₂ : Expr} {Lm : Atom} {Rm : Region}
    (hsb : SinglyBound (.letE x t₁ e₁ e₂) FD Lm Rm)
    {J₂ : Judg} (D₂ : HasType DD FD Θ J₂) (hcc₂ : D₂.ClauseComplete) (he : J₂.e = e₂) :
    (∀ l ∈ J₂.N', l.atom ∈ e₁.atomBinders.map Prod.fst → l ∈ J₂.N) ∧
    (∀ l ∈ J₂.N', l.atom ∈ e₁.atoms → l ∈ J₂.N) := by
  obtain ⟨hnd, -, hcnt, -, -⟩ := hsb
  have hnd' : ((e₁.atomBinders ++ e₂.atomBinders).map Prod.fst).Nodup := by
    have := (List.nodup_append.1 (List.nodup_append.1 hnd).1).1
    simpa [Expr.atomBinders] using this
  refine ⟨fun l hl h => ?_, fun l hl h => ?_⟩
  · rcases D₂.pendingCensus hcc₂ l hl with h' | h'
    · exact h'
    · rw [he] at h'
      rw [List.map_append] at hnd'
      exact absurd rfl ((List.nodup_append.1 hnd').2.2 _ h _ h')
  · rcases D₂.pendingCensus hcc₂ l hl with h' | h'
    · exact h'
    · rw [he] at h'
      exfalso
      obtain ⟨ab, hab, hab1⟩ := List.mem_map.1 h'
      have h₁ := hcnt ab (by simp [Expr.atomBinders, hab])
      have h₂ := Expr.count_atomBinder e₂ ab.1 ab.2 hab
      have h₃ : 0 < e₁.atoms.count ab.1 := List.count_pos_iff.2 (hab1 ▸ h)
      simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append,
        List.count_append, List.count_cons] at h₁ h₂ h₃
      split_ifs at h₁ <;> omega

end SoCal
