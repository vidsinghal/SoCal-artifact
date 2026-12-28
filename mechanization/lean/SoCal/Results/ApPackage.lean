/-
lem:preservation-ap, package items read off the caller's components: the sort
of the reduct's allocation environment and the finiteness of the other
components, discharge against the target pair (only `N_tgt ∩ F = ∅`
is read), and environment-name containment for the names D-App drops.
-/
import SoCal.Results.ApStages

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

section
variable {lout : Loc} {τ : Ty}

/-- The output family is finite (def:pathsof, `⊢wfdecl`). -/
theorem outFam_finite (hwf : WfDecl DD) : (outFam DD lout τ).Finite := by
  refine ((pathOf_finite hwf τ).image fun π => (⟨lout.atom, lout.pos.extend π⟩ : Loc)).subset ?_
  rintro l ⟨ha, π, hP, hp⟩
  refine ⟨π, hP, ?_⟩
  obtain ⟨a, q⟩ := l; simp only at ha hp; subst ha hp; rfl

/-- The reduct's allocation environment is of its sort: `A` with the output
family written at paths the family already covers (a descendant-set update). -/
theorem apA_wf {A : AEnv} {F : Path → Option Atom} (hwfA : AEnv.WF DD Θ A)
    (hF : A lout.pos.region = some (.started F)) : AEnv.WF DD Θ (apA DD Θ A lout F) :=
  hwfA.descUpdate hF _ _

/-- The sorts at lem:preservation-ap: the reduct's components keep their sorts. `Σ`,
`C`, `U` and `M` are the input's; `N ∪ F` is finite, `F` finite under
def:pathsof; `A''` keys the regions `A` keys and is of its sort. -/
theorem ap_sorts (hwf : WfDecl DD) {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {M : MEnv}
    {F : Path → Option Atom} (hF : A lout.pos.region = some (.started F))
    (h : Sorts DD Θ Sg C A N U M) : Sorts DD Θ Sg C (apA DD Θ A lout F) (N ∪ outFam DD lout τ) U M := by
  obtain ⟨hΘ, hM, hSg, hC, hA, hN, hU, hAw⟩ := h
  exact ⟨hΘ, hM, hSg, hC, hA.update _ _, hN.union (outFam_finite hwf), hU, apA_wf hAw hF⟩

/-- lem:preservation-ap, item rp:settled: `N'' = N ∪ F` is
discharged against the target pair, `N` by the discharge hypothesis and `F` by
the lemma's own condition that `N_tgt` hold no location on `L_out`. Nothing
else about `N_tgt` is read. -/
theorem ap_settled {N Ntgt Utgt : LocSet} (hset : DischargedAgainst N Ntgt Utgt)
    (hcall : ∀ l ∈ Ntgt, l.atom ≠ lout.atom) : DischargedAgainst (N ∪ outFam DD lout τ) Ntgt Utgt := by
  refine ⟨?_, hset.2⟩
  ext l
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_empty_iff_false, iff_false, not_and]
  rintro (hN | hF) hT
  · exact (Set.eq_empty_iff_forall_notMem.1 hset.1) l ⟨hN, hT⟩
  · exact hcall l hT hF.1

/-- lem:preservation-ap, item rp:grounded (environment-name containment). The
components are the caller's but for `A''` and `N ∪ F`, which add entries and
members on `L_out` at `R_out`'s positions, names `M` holds. The reduct loses the
call's location vector and argument values, whose names `M` holds too; so
every name that grounded a component in the redex is `M`'s, the reduct's, or
the declarations'. -/
theorem ap_grounded {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {M : MEnv}
    {f : Var} {locs : List Loc} {vs : List Val} {e'' : Expr} {F : Path → Option Atom}
    (hF : A lout.pos.region = some (.started F))
    {Fx : Ctx} (hgr : Grounded FD Γ Sg C A N U M (Fx.fill (.app f locs vs)))
    (hMa : ∀ a ∈ (Expr.app f locs vs).atoms, a ∈ M.atoms)
    (hMr : ∀ R ∈ (Expr.app f locs vs).regions, R ∈ M.regions)
    (hlo : lout ∈ locs) :
    Grounded FD Γ Sg C (apA DD Θ A lout F) (N ∪ outFam DD lout τ) U M (Fx.fill e'') := by
  obtain ⟨ha, hr⟩ := hgr
  have hloA : lout.atom ∈ M.atoms := hMa _ (List.mem_map.2 ⟨lout, by simp [Expr.locs, hlo], rfl⟩)
  have hloR : lout.pos.region ∈ M.regions :=
    hMr _ (List.mem_append_left _ (List.mem_map.2 ⟨lout, by simp [Expr.locs, hlo], rfl⟩))
  -- an old name is `M`'s, the redex's (so `M`'s) or the declarations'
  have hold : ∀ a, a ∈ M.atoms ∪ {a | a ∈ (Fx.fill (Expr.app f locs vs)).atoms} ∪ {a | a ∈ funsAtoms FD} →
      a ∈ M.atoms ∪ {a | a ∈ (Fx.fill e'').atoms} ∪ {a | a ∈ funsAtoms FD} := by
    rintro a ((h | h) | h)
    · exact Or.inl (Or.inl h)
    · rcases Ctx.fill_atoms Fx _ e'' h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl (hMa a h))
    · exact Or.inr h
  have holdR : ∀ R, R ∈ M.regions ∪ {R | R ∈ (Fx.fill (Expr.app f locs vs)).regions} ∪ {R | R ∈ funsRegions FD} →
      R ∈ M.regions ∪ {R | R ∈ (Fx.fill e'').regions} ∪ {R | R ∈ funsRegions FD} := by
    rintro R ((h | h) | h)
    · exact Or.inl (Or.inl h)
    · rcases Ctx.fill_regions' Fx _ e'' h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl (hMr R h))
    · exact Or.inr h
  refine ⟨fun a h => ?_, fun R h => ?_⟩
  · rcases h with (((((h | h) | h) | h) | h) | h)
    · exact hold a (ha (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
    · exact hold a (ha (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
    · exact hold a (ha (Or.inl (Or.inl (Or.inl (Or.inr h)))))
    · rcases AEnv.atoms_set hF famDescUpdate_values h with h | h
      · exact hold a (ha (Or.inl (Or.inl (Or.inr h))))
      · rw [Set.mem_singleton_iff.1 h]; exact Or.inl (Or.inl hloA)
    · obtain ⟨l, hl | hl, rfl⟩ := h
      · exact hold _ (ha (Or.inl (Or.inr ⟨l, hl, rfl⟩)))
      · rw [hl.1]; exact Or.inl (Or.inl hloA)
    · exact hold a (ha (Or.inr h))
  · rcases h with (((((h | h) | h) | h) | h) | h)
    · exact holdR R (hr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
    · exact holdR R (hr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
    · exact holdR R (hr (Or.inl (Or.inl (Or.inl (Or.inr h)))))
    · have h' : (A R).isSome := by
        by_cases e : R = lout.pos.region
        · subst e; simp [hF]
        · simpa [apA, AEnv.set, Function.update_of_ne e, AEnv.regionsOcc] using h
      exact holdR R (hr (Or.inl (Or.inl (Or.inr h'))))
    · obtain ⟨l, hl | hl, rfl⟩ := h
      · exact holdR _ (hr (Or.inl (Or.inr ⟨l, hl, rfl⟩)))
      · obtain ⟨-, π, -, hp⟩ := hl
        rw [hp]; exact Or.inl (Or.inl hloR)
    · exact holdR R (hr (Or.inr h))

end

end SoCal
