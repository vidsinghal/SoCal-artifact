/-
lem:name-census in the form containment uses: at a T-Case redex whose
configuration is store-well-formed and of its sort, a name of the six
components occurring in a clause is `M`'s, or is a region every clause names
(one every clause starts, their shared output starting it).
-/
import SoCal.Results.NameCensus

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

theorem MRes.names' {M : MEnv} {l : Loc} {c : Cursor} (h : MRes DD Θ M l c) :
    l.atom ∈ M.atoms ∧ l.pos.region ∈ MEnv.regions M := MDef.names ⟨c, h⟩

/-- The atoms `M` names include every atom of `Σ`, `N`, `U` and the families of
`A` (clauses swf:complete, swf:nursery, swf:claims-walk and awf:entry, with the
allocation sort). -/
theorem storeWF_atoms {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {M : MEnv} {S : Store}
    (h : StoreWF DD Θ Sg C A N U M S) (hA : AEnv.WF DD Θ A) {a : Atom}
    (ha : a ∈ LocSet.atoms Sg ∨ a ∈ LocSet.atoms N ∨ a ∈ LocSet.atoms U ∨ a ∈ A.atoms) : a ∈ M.atoms := by
  rcases ha with ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩ | ⟨R, F, π, hR, hF⟩
  · exact (h.complete l hl).1.names.1
  · obtain ⟨c, hc, -⟩ := h.nursery l hl; exact hc.names'.1
  · obtain ⟨c, hc, -⟩ := h.claimsWalk l hl; exact hc.names'.1
  · obtain ⟨τ, hτ, hdom⟩ := hA R F hR
    have hp : PathOf DD τ π := (hdom π).1 (by simp [hF])
    have hobs : AObs DD Θ A ⟨R, π⟩ (.loc ⟨a, ⟨R, π⟩⟩) := ⟨⟨τ, hτ, hp⟩, Or.inr ⟨F, a, hR, hF, rfl⟩⟩
    exact (h.allocation.2 ⟨R, π⟩ ⟨by simp [hR], ⟨τ, hτ, hp⟩⟩ _ hobs).1.names.1

/-- The regions `M` names include every region of `Σ`, `N`, `U` and every
started region of `A`. -/
theorem storeWF_regions {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {M : MEnv} {S : Store}
    (h : StoreWF DD Θ Sg C A N U M S) (hA : AEnv.WF DD Θ A) {r : Region}
    (hr : r ∈ LocSet.regions Sg ∨ r ∈ LocSet.regions N ∨ r ∈ LocSet.regions U ∨ A.Started r) :
    r ∈ MEnv.regions M := by
  rcases hr with ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩ | ⟨F, hR⟩
  · exact (h.complete l hl).1.names.2
  · obtain ⟨c, hc, -⟩ := h.nursery l hl; exact hc.names'.2
  · obtain ⟨c, hc, -⟩ := h.claimsWalk l hl; exact hc.names'.2
  · obtain ⟨τ, hτ, hdom⟩ := hA r F hR
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 ((hdom []).2 (PathOf.nil τ))
    have hobs : AObs DD Θ A ⟨r, []⟩ (.loc ⟨a, ⟨r, []⟩⟩) := ⟨⟨τ, hτ, .nil τ⟩, Or.inr ⟨F, a, hR, ha, rfl⟩⟩
    exact (h.allocation.2 ⟨r, []⟩ ⟨by simp [hR], ⟨τ, hτ, .nil τ⟩⟩ _ hobs).1.names.2

/-- lem:name-census (Where a clause's names come from). At a
clause-complete T-Case derivation whose components are store-well-formed
against `M, S`, with `A` of its sort and `Γ`'s locations in `Σ` (`LocsIn`): a
location atom or region of the six components occurring in clause `j` is
(1) an atom `M` names, or (2) a region `M` names, or one every clause names,
the shared output `A_o` starting it while `A` does not. `⊢wfdecl` is not
needed. -/
theorem lem_name_census {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {Ao : AEnv} {No Uo : LocSet} {v : Val} {pats : List Pat} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .case v pats, t⟩) (hcc : D.ClauseComplete)
    {M : MEnv} {S : Store} (hswf : StoreWF DD Θ Sg C A N U M S) (hA : AEnv.WF DD Θ A)
    (hΓ : LocsIn Γ Sg) (j : Fin pats.length) :
    (∀ a, (a ∈ Γ.atoms ∨ a ∈ LocSet.atoms Sg ∨ a ∈ C.atoms ∨ a ∈ A.atoms ∨ a ∈ LocSet.atoms N ∨
        a ∈ LocSet.atoms U) → a ∈ pats[j].atoms → a ∈ M.atoms) ∧
    (∀ r, (r ∈ Γ.regions ∨ r ∈ LocSet.regions Sg ∨ r ∈ C.regions ∨ r ∈ A.regionsOcc ∨
        r ∈ LocSet.regions N ∨ r ∈ LocSet.regions U) → r ∈ pats[j].regions →
        r ∈ MEnv.regions M ∨ ((∀ i : Fin pats.length, r ∈ pats[i].regions) ∧ Ao.Started r ∧ ¬ A.Started r)) := by
  cases D with
  | tCase _ _ _ _ _ _ _ _ _ _ τs'' ls _ _ Dv hd hc Dpat =>
  obtain ⟨-, -, hcl⟩ := hcc
  have hls : ls ∈ Sg := (Dv.val_facts rfl).2.2.2.1
  have hM : ∀ a, (a ∈ LocSet.atoms Sg ∨ a ∈ LocSet.atoms N ∨ a ∈ LocSet.atoms U ∨ a ∈ A.atoms) →
      a ∈ M.atoms := fun a => storeWF_atoms hswf hA
  have hMr : ∀ r, (r ∈ LocSet.regions Sg ∨ r ∈ LocSet.regions N ∨ r ∈ LocSet.regions U ∨ A.Started r) →
      r ∈ MEnv.regions M := fun r => storeWF_regions hswf hA
  have hΓa : ∀ a ∈ Γ.atoms, a ∈ LocSet.atoms Sg := fun a ⟨x, t', hx, he⟩ => ⟨t'.loc, hΓ x t' hx, he⟩
  have hΓr : ∀ r ∈ Γ.regions, r ∈ LocSet.regions Sg := fun r ⟨x, t', hx, he⟩ => ⟨t'.loc, hΓ x t' hx, he⟩
  refine ⟨fun a ha hj => ?_, fun r hr hj => ?_⟩
  · rcases ha with ha | ha | ha | ha | ha | ha
    · exact hM _ (Or.inl (hΓa a ha))
    · exact hM _ (Or.inl ha)
    · -- a name of `C`: the census on clause `j` reads it from `Σ, N, U, A`, a binder being fresh for `C`
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hj
      rcases atom_census_rec.2 _ (Dpat j) (hcl j) l hl with h | h | h | h | h
      · exact absurd ha ((bound_fresh_rec.2 _ (Dpat j) (hcl j)).1 _ h)
      · exact hM _ (Or.inl h)
      · exact hM _ (Or.inr (Or.inl h))
      · exact hM _ (Or.inr (Or.inr (Or.inl h)))
      · exact hM _ (Or.inr (Or.inr (Or.inr h)))
    · exact hM _ (Or.inr (Or.inr (Or.inr ha)))
    · exact hM _ (Or.inr (Or.inl ha))
    · exact hM _ (Or.inr (Or.inr (Or.inl ha)))
  · -- the census on clause `j`
    rcases region_census_rec.2 _ (Dpat j) (hcl j) r hj with h | h
    · rcases h with h | h | h | h | h | h
      · -- bound in the clause: fresh for `C` and unkeyed in `A`; so `r` came from `Γ, Σ, N, U`
        obtain ⟨hC, hAr⟩ := (bound_fresh_rec.2 _ (Dpat j) (hcl j)).2 r h
        rcases hr with hr | hr | hr | hr | hr | hr
        · exact Or.inl (hMr _ (Or.inl (hΓr r hr)))
        · exact Or.inl (hMr _ (Or.inl hr))
        · exact absurd hr hC
        · exact absurd hAr (Option.isSome_iff_ne_none.mp hr)
        · exact Or.inl (hMr _ (Or.inr (Or.inl hr)))
        · exact Or.inl (hMr _ (Or.inr (Or.inr (Or.inl hr))))
      · exact Or.inl (hMr _ (Or.inl h))
      · exact Or.inl (hMr _ (Or.inr (Or.inl h)))
      · exact Or.inl (hMr _ (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inl (hMr _ (Or.inr (Or.inr (Or.inr h))))
      · -- the shared output starts it: if `A` did too, `M` names it; else every clause writes it
        by_cases hAs : A.Started r
        · exact Or.inl (hMr _ (Or.inr (Or.inr (Or.inr hAs))))
        · refine Or.inr ⟨fun i => ?_, h, hAs⟩
          by_contra hni
          have hfr : Ao r = A r := aFrame_rec.2 _ (Dpat i) (hcl i) r hni
          obtain ⟨F, hF⟩ := h
          exact hAs ⟨F, by rw [← hfr]; exact hF⟩
    · exact Or.inl (hMr _ (Or.inl ⟨ls, hls, h.symm⟩))

end SoCal
