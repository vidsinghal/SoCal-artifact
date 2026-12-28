/-
lem:preservation-ca, step 3 (outputs unchanged): an atom the input
allocation, pending and consumable environments do not carry, and that no
binder of the subject binds, appears in no output; and the result stands on it
only as a member of the complete-location set. (The document's argument at
lem:preservation-ca's "σ fixes the outputs" paragraph, through lem:nursery,
lem:claim-removal and lem:result-loc, taken as one induction.)
-/
import SoCal.Results.OutputAtoms
import SoCal.Results.ResultLoc
import SoCal.Results.PendingOut

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- The census's conclusion at a judgment's components. -/
def FreshOutConcl (a : Atom) (Sg : LocSet) (A' : AEnv) (N' U' : LocSet) (t : LTy) : Prop :=
  a ∉ A'.atoms ∧ a ∉ LocSet.atoms N' ∧ a ∉ LocSet.atoms U' ∧ (t.loc.atom = a → t.loc ∈ Sg)

theorem freshOut_rec :
    (∀ J (D : HasType DD FD Θ J), D.ClauseComplete → ∀ a, a ∉ J.A.atoms → a ∉ LocSet.atoms J.N →
      a ∉ LocSet.atoms J.U → a ∉ J.e.atomBinders.map Prod.fst → FreshOutConcl a J.Sg J.A' J.N' J.U' J.t) ∧
    (∀ J (D : PatType DD FD Θ J), D.ClauseComplete → ∀ a, a ∉ J.A.atoms → a ∉ LocSet.atoms J.N →
      a ∉ LocSet.atoms J.U → a ∉ J.pat.atomBinders.map Prod.fst →
        FreshOutConcl a J.Sg J.A' J.N' J.U' J.t) := by
  refine ⟨fun J D => ?_, fun J D => ?_⟩
  all_goals
  first
  | refine HasType.rec
      (motive_1 := fun Θ J D => D.ClauseComplete → ∀ a, a ∉ J.A.atoms → a ∉ LocSet.atoms J.N →
        a ∉ LocSet.atoms J.U → a ∉ J.e.atomBinders.map Prod.fst → FreshOutConcl a J.Sg J.A' J.N' J.U' J.t)
      (motive_2 := fun Θ J D => D.ClauseComplete → ∀ a, a ∉ J.A.atoms → a ∉ LocSet.atoms J.N →
        a ∉ LocSet.atoms J.U → a ∉ J.pat.atomBinders.map Prod.fst →
          FreshOutConcl a J.Sg J.A' J.N' J.U' J.t)
      ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  | refine PatType.rec
      (motive_1 := fun Θ J D => D.ClauseComplete → ∀ a, a ∉ J.A.atoms → a ∉ LocSet.atoms J.N →
        a ∉ LocSet.atoms J.U → a ∉ J.e.atomBinders.map Prod.fst → FreshOutConcl a J.Sg J.A' J.N' J.U' J.t)
      (motive_2 := fun Θ J D => D.ClauseComplete → ∀ a, a ∉ J.A.atoms → a ∉ LocSet.atoms J.N →
        a ∉ LocSet.atoms J.U → a ∉ J.pat.atomBinders.map Prod.fst →
          FreshOutConcl a J.Sg J.A' J.N' J.U' J.t)
      ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar =>
    intro Θ Γ Sg C A N U x τ τR l hΓ hS hR hτ _ a hA hN hU _
    exact ⟨hA, hN, hU, fun _ => hS⟩
  case tLoc =>
    intro Θ Γ Sg C A N U τ τR l hS hR hτ _ a hA hN hU _
    exact ⟨hA, hN, hU, fun _ => hS⟩
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc a hA hN hU hb
    simp only [Expr.atomBinders, List.map_append, List.mem_append, not_or] at hb
    obtain ⟨hA', hN', hU', hl⟩ := ih₁ hcc.1 a hA hN hU hb.1
    obtain ⟨hA'', hN'', hU'', ht⟩ := ih₂ hcc.2 a hA' hN' hU' hb.2
    refine ⟨hA'', hN'', hU'', fun he => ?_⟩
    rcases ht he with h | h
    · exact h
    · rw [Set.mem_singleton_iff.1 h] at he ⊢; exact hl he
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc a hA hN hU hb
    obtain ⟨hne, -, hcl⟩ := hcc
    have h0 : 0 < pats.length := List.length_pos_of_ne_nil hne
    refine ihp ⟨0, h0⟩ (hcl ⟨0, h0⟩) a hA hN hU fun h => hb ?_
    simp only [Expr.atomBinders]
    exact (Pat.atomBinders_sublist_list (List.getElem_mem h0)).subset h
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA₀ hτ hfresh hN'' hres D ih hcc a hA hN hU hb
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons, not_or] at hb
    refine ih hcc a (fun h => ?_) (fun h => ?_) hU hb.2
    · rcases AEnv.atoms_start h with h | h
      · exact hA h
      · exact hb.1 (Set.mem_singleton_iff.1 h)
    · rcases LocSet.atoms_union h with h | h
      · exact hN h
      · exact hb.1 (Set.mem_singleton_iff.1 (LocSet.atoms_of_atom (fun l hl => hl.1) h))
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA₀ hN₀ hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc a hA hN hU hb
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons, not_or] at hb
    refine ih hcc a (fun h => ?_) (fun h => ?_) hU hb.2
    · rcases AEnv.atoms_set hF famDescUpdate_values h with h | h
      · exact hA h
      · exact hb.1 (Set.mem_singleton_iff.1 h)
    · rcases LocSet.atoms_union (LocSet.atoms_mono Set.sdiff_subset h) with h | h
      · exact hN h
      · exact hb.1 (Set.mem_singleton_iff.1 (LocSet.atoms_of_atom (fun l hl => hl.1) h))
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA₀ hN₀ hS hU₀ hty hchain hfresh hN'' hres
      hF D ih hcc a hA hN hU hb
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons, not_or] at hb
    refine ih hcc a (fun h => ?_) (fun h => ?_) hU hb.2
    · rcases AEnv.atoms_set hF famUpdate_values h with h | h
      · exact hA h
      · exact hb.1 (Set.mem_singleton_iff.1 h)
    · rcases LocSet.atoms_union h with h | h
      · exact hN h
      · exact hb.1 (Set.mem_singleton_iff.1 (LocSet.atoms_of_atom (fun l hl => by rw [Set.mem_singleton_iff.1 hl]) h))
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA₀ hS hR hτ' hU₀ hN₀ hnonroot hbelow hfresh
      hN'' hres hF D ih hcc a hA hN hU hb
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons, not_or] at hb
    refine ih hcc a (fun h => ?_) (fun h => ?_) hU hb.2
    · rcases AEnv.atoms_set hF famDescUpdate_values h with h | h
      · exact hA h
      · exact hb.1 (Set.mem_singleton_iff.1 h)
    · rcases LocSet.atoms_union h with h | h
      · exact hN h
      · exact hb.1 (Set.mem_singleton_iff.1 (LocSet.atoms_of_atom (fun l hl => hl.1) h))
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F _ _ _ _ _ _ _ _ hN₀ _ _ _ _ _ _ hF _ _ _ _ _ a hA hN hU _
    have hL : L ≠ a := fun he => hN ⟨⟨L, ρ⟩, hN₀, he⟩
    refine ⟨fun h => ?_, fun h => hN (LocSet.atoms_mono (Set.sdiff_subset.trans
      (Set.sdiff_subset.trans Set.sdiff_subset)) h), fun h => ?_, fun he => absurd he hL⟩
    · rcases AEnv.atoms_set hF famDescUpdate_values h with h | h
      · exact hA h
      · exact hL (Set.mem_singleton_iff.1 h).symm
    · rcases LocSet.atoms_union h with h | h
      · exact hU (LocSet.atoms_mono (Set.sdiff_subset.trans Set.sdiff_subset) h)
      · exact hL (LocSet.atoms_of_atom (fun l hl => by rw [Set.mem_singleton_iff.1 hl]) h).symm
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro _ _ _ _ _ _ _ hN₀ _ _ _ _ _ _ _ _ a hA hN hU _
    have hL : lout.atom ≠ a := fun he => hN ⟨lout, hN₀, he⟩
    refine ⟨hA, fun h => hN (LocSet.atoms_mono Set.sdiff_subset h), fun h => ?_, fun he => absurd he hL⟩
    rcases LocSet.atoms_union h with h | h
    · exact hU h
    · exact hL (LocSet.atoms_of_atom (fun l hl => by rw [Set.mem_singleton_iff.1 hl]) h).symm
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hcc a hA hN hU hb
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih hcc a (fun h => hA (AEnv.atoms_insertUnstarted h)) hN hU hb
    -- the masked outputs name fewer atoms
    refine ⟨fun ⟨R', F, π, hF, hπ⟩ => h₁ ⟨R', F, π, ?_, hπ⟩, h₂,
      fun h => h₃ (LocSet.atoms_mono (fun l hl => hl.1) h), h₄⟩
    by_cases e : R' = R
    · subst e; simp [AEnv.remove] at hF
    · simpa [AEnv.remove, Function.update_of_ne e] using hF
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc a hA hN hU hb
    simp only [Pat.atomBinders, List.map_append, List.map_map, List.mem_append, not_or] at hb
    obtain ⟨hA', hN', hU', ht⟩ := ih hcc a hA hN hU (by simpa [Function.comp_def] using hb.2)
    refine ⟨hA', hN', hU', fun he => ?_⟩
    rcases ht he with h | ⟨b, hbm, hbl⟩
    · exact h
    · have hb₁ := hb.1
      simp only [List.mem_map, Prod.exists, not_exists, not_and] at hb₁
      exact absurd (by rw [← he, ← hbl]; rfl) (hb₁ b.1 b.2 hbm)

end SoCal
