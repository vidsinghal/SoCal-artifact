/-
lem:preservation-le, *Carrying the continuation*, the renaming step: `D_2`,
typed at `Θ` and `Γ';Σ';C;A_1;N_1;U_1`, read at `Θ''` and at the renamed
components, by the identity, lem:rename-atom (`L ↦ L_f`) or lem:subst-reg
(`R ↦ R_f`), keeping `W` and `MustAgree` up to the renaming's action on
positions (lem:mustagree-rename). The scope readings give `e₂ρ = e₂`,
`Γ'ρ = Γ'` and `Σ'ρ = Σρ ∪ {l}` (lem:preservation-le's paragraph).
-/
import SoCal.Results.LEScope
import SoCal.Results.MustAgreeRename
import SoCal.Results.RegionCensus
import SoCal.Skeleton.Stmts
import SoCal.Results.LEKeyRestrict
import SoCal.Results.TransformTraces
import SoCal.Results.WorldWeakenTraces

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### The renaming's action on positions -/

/-- A step renaming acts on positions through its region map alone. -/
def Renaming.pos : Renaming → Pos → Pos
  | .region R Rf => RegRen.pos R Rf
  | _ => fun q => q

/-- (The reading of `AtomRen.loc_self'` in `Results/CaseRename`, restated here
so that this module does not wait on the case modules.) -/
theorem AtomRen.loc_self_ne {L Lf : Atom} {l : Loc} (h : l.atom ≠ L) : AtomRen.loc L Lf l = l := by
  cases l; simp [AtomRen.loc, Loc.mapAtom, Atom.rename, h]

/-- (The reading of `AtomRen.lty_self'` in `Results/CaseRename`.) -/
theorem AtomRen.lty_self_ne {L Lf : Atom} {t : LTy} (h : t.loc.atom ≠ L) : AtomRen.lty L Lf t = t := by
  cases t; simp [AtomRen.lty, LTy.mapLoc, AtomRen.loc_self_ne h]

/-- (The reading of `AtomRen.tenv_self'` in `Results/PreservationLS`.) -/
theorem AtomRen.tenv_self_ne {L Lf : Atom} {Γ : TEnv} (h : L ∉ Γ.atoms) : AtomRen.tenv L Lf Γ = Γ := by
  funext x
  cases hx : Γ x with
  | none => simp [AtomRen.tenv, hx]
  | some t => simp [AtomRen.tenv, hx, AtomRen.lty_self_ne (L := L) (Lf := Lf) (fun he => h ⟨x, t, hx, he⟩)]

theorem AtomRen.expr_self' {L Lf : Atom} {e : Expr} (h : L ∉ e.atoms) : AtomRen.expr L Lf e = e :=
  Expr.mapLocs_self e (fun l hl => AtomRen.loc_self_ne fun he => h (he ▸ List.mem_map_of_mem hl))
    (fun _ _ => rfl)

theorem BStep.freshRegions_fresh {whole : Expr} {S : Store} {M : MEnv} {r : Expr} {Θ' : Theta} {S' : Store}
    {M' : MEnv} {r' : Expr} (B : BStep DD FD whole Θ S M r Θ' S' M' r') :
    ∀ R ∈ B.freshRegions, FreshRegionDyn FD Θ S M whole R := by
  cases B with
  | letRegion R₀ τ e Rf hf => intro R hR; simp [BStep.freshRegions] at hR; subst hR; exact hf
  | app f locs vs ts xs e e₀ s rest hfun hshape hxs hlocs hcons hs hfr => exact hs.2.2.2.2.1
  | _ => intro R hR; simp [BStep.freshRegions] at hR

/-! ### What each renaming does to the region typing environment -/

theorem BStep.theta_of_id {whole : Expr} {S : Store} {M : MEnv} {r : Expr} {Θ' : Theta} {S' : Store}
    {M' : MEnv} {r' : Expr} (B : BStep DD FD whole Θ S M r Θ' S' M' r') (h : B.renaming = .id) : Θ' = Θ := by
  cases B <;> first | rfl | simp [BStep.renaming] at h

theorem BStep.theta_of_atom {whole : Expr} {S : Store} {M : MEnv} {r : Expr} {Θ' : Theta} {S' : Store}
    {M' : MEnv} {r' : Expr} (B : BStep DD FD whole Θ S M r Θ' S' M' r') {L Lf : Atom}
    (h : B.renaming = .atom L Lf) : Θ' = Θ := by
  cases B <;> first | rfl | simp [BStep.renaming] at h

theorem BStep.theta_of_region {whole : Expr} {S : Store} {M : MEnv} {r : Expr} {Θ' : Theta} {S' : Store}
    {M' : MEnv} {r' : Expr} (B : BStep DD FD whole Θ S M r Θ' S' M' r') {R Rf : Region}
    (h : B.renaming = .region R Rf) : ∃ τ e, r = .letregion R τ e ∧ Θ' = Function.update Θ Rf (some τ) := by
  cases B with
  | letRegion R₀ τ e Rf₀ _ =>
    simp only [BStep.renaming, Renaming.region.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨τ, e, rfl, rfl⟩
  | _ => simp [BStep.renaming] at h

/-! ### Freshness of the judgment `D₂` concludes -/

/-- A region absent from a clause-complete derivation's inputs and subject is
absent from its whole judgment (its outputs and located type name only input
regions and the subject's, `HasType.outputNames`). -/
theorem HasType.regionsIn_of_inputs {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) {R : Region}
    (h : R ∉ InputRegions J.Γ J.Sg J.C J.A J.N J.U J.e.regions) : R ∉ RegRen.Judg.regionsIn J := by
  have hout := (D.outputNames hcc).1
  intro hR
  simp only [RegRen.Judg.regionsIn, Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff] at hR
  rcases hR with (((((((((hΓ | hS) | hC) | hA) | hN) | hU) | hA') | hN') | hU') | he) | ht
  · exact h (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hΓ))))))
  · exact h (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hS))))))
  · exact h (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hC)))))
  · exact h (Or.inl (Or.inl (Or.inl (Or.inr hA))))
  · exact h (Or.inl (Or.inl (Or.inr hN)))
  · exact h (Or.inl (Or.inr hU))
  · exact h (hout (Or.inl (Or.inl (Or.inl hA'))))
  · exact h (hout (Or.inl (Or.inl (Or.inr hN'))))
  · exact h (hout (Or.inl (Or.inr hU')))
  · exact h (Or.inr he)
  · exact h (hout (Or.inr ht))

/-! ### The renaming step -/

section
variable {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {A₁ : AEnv} {N₁ U₁ : LocSet}
  {Ao : AEnv} {No Uo : LocSet} {x : Var} {τ₁ : Ty} {l : Loc} {e₁ e₂ : Expr} {t : LTy}

/-- The carried continuation, renamed: `D₂` read at `Θ''` and at
`Γ';Σρ ∪ {l};Cρ;A₁ρ;N₁ρ;U₁ρ`, concluding at `A_oρ;N_oρ;U_oρ` and `tρ`, by a
clause-complete derivation whose `W` and `MustAgree` are `D₂`'s, moved by the
renaming's action on positions. The hypotheses: the scope readings at the
`let` (`hsb`, the subject's own binder discipline), the redex's typing rule
(through `D₁`), and freshness of the renamed-to names for the six input
components and the subject (`hfa`, `hfr`). -/
theorem le_carry_rename {whole : Expr} {S : Store} {M : MEnv} {r : Expr} {Θ'' : Theta} {S'' : Store}
    {M'' : MEnv} {r' : Expr} (B : BStep DD FD whole Θ S M r Θ'' S'' M'' r') (E' : Ctx) (he₁ : e₁ = E'.fill r)
    (D₁ : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A₁, N₁, U₁, e₁, ⟨τ₁, l⟩⟩) (hcc₁ : D₁.ClauseComplete)
    (D₂ : HasType DD FD Θ ⟨Function.update Γ x (some ⟨τ₁, l⟩), Sg ∪ {l}, C, A₁, N₁, U₁, Ao, No, Uo, e₂, t⟩)
    (hcc₂ : D₂.ClauseComplete) {Lb : Atom} {Rb : Region}
    (hsb : SinglyBound (.letE x ⟨τ₁, l⟩ e₁ e₂) FD Lb Rb)
    (hfa : ∀ a ∈ B.freshAtoms, AtomFreshEnvs a Γ Sg C A N U ∧ a ∉ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).atoms)
    (hfr : ∀ R ∈ B.freshRegions, RegionFreshEnvs R Γ Sg C A N U ∧ R ∉ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).regions)
    :
    ∃ D₂' : HasType DD FD Θ'' ⟨Function.update Γ x (some ⟨τ₁, l⟩), B.renaming.locSet Sg ∪ {l},
        B.renaming.cenv C, B.renaming.aenv A₁, B.renaming.locSet N₁, B.renaming.locSet U₁,
        B.renaming.aenv Ao, B.renaming.locSet No, B.renaming.locSet Uo, e₂, B.renaming.lty t⟩,
      D₂'.ClauseComplete ∧ tracesW D₂'.traces = B.renaming.pos '' tracesW D₂.traces ∧
        D₂'.mustAgree = B.renaming.pos '' D₂.mustAgree ∧
        ∀ L Lf, B.renaming = .atom L Lf →
          DNode.Corr (AtomRen.judg L Lf) (AtomRen.pjudg L Lf) (DNode.e _ _ D₂) (DNode.e _ _ D₂') := by
  have hlet : ∀ {y : Atom}, y ∈ e₁.atoms ∨ y = l.atom ∨ y ∈ e₂.atoms → y ∈ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).atoms := by
    intro y hy
    simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append, List.mem_cons,
      List.mem_append] at hy ⊢
    tauto
  have hletR : ∀ {y : Region}, y ∈ e₁.regions ∨ y = l.pos.region ∨ y ∈ e₂.regions →
      y ∈ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).regions := by
    intro y hy
    simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
      List.mem_cons, List.mem_append] at hy ⊢
    tauto
  rcases B.renaming_cases with hid | ⟨L, Lf, b, hB, hbin, hfA⟩ | ⟨R, Rf, b, hB, hbin, hfR⟩
  · -- the identity
    obtain rfl := B.theta_of_id hid
    rw [hid]
    have hJ : (⟨Function.update Γ x (some ⟨τ₁, l⟩), Sg ∪ {l}, C, A₁, N₁, U₁, Ao, No, Uo, e₂, t⟩ : Judg) =
        ⟨Function.update Γ x (some ⟨τ₁, l⟩), Renaming.id.locSet Sg ∪ {l}, Renaming.id.cenv C,
          Renaming.id.aenv A₁, Renaming.id.locSet N₁, Renaming.id.locSet U₁, Renaming.id.aenv Ao,
          Renaming.id.locSet No, Renaming.id.locSet Uo, e₂, Renaming.id.lty t⟩ := by
      simp only [Renaming.locSet_id, Renaming.lty_id]; rfl
    refine ⟨HasType.cast hJ D₂, ?_, ?_, ?_, fun L Lf h => by cases h⟩
    · exact HasType.cast_cc hJ D₂ hcc₂
    · rw [HasType.traces_cast]; simp [Renaming.pos]
    · rw [HasType.mustAgree_cast]; simp [Renaming.pos]
  · -- an atom, `L ↦ L_f`
    obtain rfl := B.theta_of_atom hB
    rw [hB]
    have hbin₁ : (L, b) ∈ e₁.atomBinders := he₁ ▸ Ctx.atomBinders_fill E' r hbin
    obtain ⟨hL₂, hLl, hLb⟩ := singlyBound_let_scope_atom hsb .hole rfl hbin₁
    have hLin : AtomFreshEnvs L Γ Sg C A N U := B.renaming_atom_fresh hB D₁ E' he₁
    obtain ⟨hLf, hLfw⟩ := hfa Lf (by rw [hfA]; exact List.mem_singleton_self _)
    have hLfl : l.atom ≠ Lf := fun h => hLfw (hlet (Or.inr (Or.inl h.symm)))
    have hLf₁ : Lf ∉ e₁.atoms := fun h => hLfw (hlet (Or.inl h))
    have hLf₂ : Lf ∉ e₂.atoms := fun h => hLfw (hlet (Or.inr (Or.inr h)))
    have hout := lem_output_atoms D₁ hcc₁
    have hLfI : Lf ∉ InputAtoms Γ Sg C A N U e₁.locs := by
      rintro ((((((h | h) | h) | h) | h) | h) | h)
      · exact hLf.1 h
      · exact hLf.2.1 h
      · exact hLf.2.2.1 h
      · exact hLf.2.2.2.1 h
      · exact hLf.2.2.2.2.1 h
      · exact hLf.2.2.2.2.2 h
      · exact hLf₁ h
    have hLfin : Lf ∉ InputAtoms (Function.update Γ x (some ⟨τ₁, l⟩)) (Sg ∪ {l}) C A₁ N₁ U₁ e₂.locs := by
      rintro ((((((h | h) | h) | h) | h) | h) | h)
      · rcases TEnv.atoms_update h with h | h
        · exact hLf.1 h
        · exact hLfl (Set.mem_singleton_iff.1 h).symm
      · rcases LocSet.atoms_union_single h with h | h
        · exact hLf.2.1 h
        · exact hLfl (Set.mem_singleton_iff.1 h).symm
      · exact hLf.2.2.1 h
      · exact hLfI (hout (Or.inl (Or.inl h)))
      · exact hLfI (hout (Or.inl (Or.inr h)))
      · exact hLfI (hout (Or.inr h))
      · exact hLf₂ h
    obtain ⟨D', hco, hcc', hW, -, -, hMA⟩ := lem_mustagree_rename_atom L Lf D₂ hcc₂ hLfin hLb
    have hJ : AtomRen.judg L Lf ⟨Function.update Γ x (some ⟨τ₁, l⟩), Sg ∪ {l}, C, A₁, N₁, U₁, Ao, No, Uo, e₂, t⟩ =
        ⟨Function.update Γ x (some ⟨τ₁, l⟩), (Renaming.atom L Lf).locSet Sg ∪ {l},
          (Renaming.atom L Lf).cenv C, (Renaming.atom L Lf).aenv A₁, (Renaming.atom L Lf).locSet N₁,
          (Renaming.atom L Lf).locSet U₁, (Renaming.atom L Lf).aenv Ao, (Renaming.atom L Lf).locSet No,
          (Renaming.atom L Lf).locSet Uo, e₂, (Renaming.atom L Lf).lty t⟩ := by
      simp only [AtomRen.judg]
      rw [AtomRen.tenv_update, AtomRen.tenv_self_ne hLin.1, AtomRen.lty_self_ne (t := ⟨τ₁, l⟩) hLl,
        AtomRen.locSet_union, AtomRen.locSet_singleton, AtomRen.loc_self_ne hLl, AtomRen.expr_self' hL₂]
      rfl
    refine ⟨HasType.cast hJ D', HasType.cast_cc hJ D' hcc', ?_, ?_, fun L' Lf' h => ?_⟩
    · rw [HasType.traces_cast, hW]; simp [Renaming.pos]
    · rw [HasType.mustAgree_cast, hMA]; simp [Renaming.pos]
    · simp only [Renaming.atom.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      rw [DNode.e_hcast]; exact hco
  · -- a region, `R ↦ R_f`
    obtain ⟨τ, e, hr, hΘ''⟩ := B.theta_of_region hB
    subst hΘ''
    rw [hB]
    have hbin₁ : (R, b) ∈ e₁.regionBinders := he₁ ▸ Ctx.regionBinders_fill E' r hbin
    obtain ⟨hR₂, hRl, -⟩ := singlyBound_let_scope_region hsb .hole rfl hbin₁
    have hRin : RegionFreshEnvs R Γ Sg C A N U := B.renaming_region_fresh hB D₁ E' he₁
    obtain ⟨hRf, hRfw⟩ := hfr Rf (by rw [hfR]; exact List.mem_singleton_self _)
    have hRfl : l.pos.region ≠ Rf := fun h => hRfw (hletR (Or.inr (Or.inl h.symm)))
    have hRf₁ : Rf ∉ e₁.regions := fun h => hRfw (hletR (Or.inl h))
    have hRf₂ : Rf ∉ e₂.regions := fun h => hRfw (hletR (Or.inr (Or.inr h)))
    have hout₁ := (D₁.outputNames hcc₁).1
    have hRfI : Rf ∉ InputRegions Γ Sg C A N U e₁.regions := by
      rintro ((((((h | h) | h) | h) | h) | h) | h)
      · exact hRf.1 h
      · exact hRf.2.1 h
      · exact hRf.2.2.1 h
      · exact hRf.2.2.2.1 h
      · exact hRf.2.2.2.2.1 h
      · exact hRf.2.2.2.2.2 h
      · exact hRf₁ h
    have hRfin : Rf ∉ InputRegions (Function.update Γ x (some ⟨τ₁, l⟩)) (Sg ∪ {l}) C A₁ N₁ U₁ e₂.regions := by
      rintro ((((((h | h) | h) | h) | h) | h) | h)
      · rcases TEnv.regions_update h with h | h
        · exact hRf.1 h
        · exact hRfl (Set.mem_singleton_iff.1 h).symm
      · rcases LocSet.regions_union h with h | ⟨m, hm, rfl⟩
        · exact hRf.2.1 h
        · exact hRfl (by rw [Set.mem_singleton_iff.1 hm])
      · exact hRf.2.2.1 h
      · exact hRfI (hout₁ (Or.inl (Or.inl (Or.inl h))))
      · exact hRfI (hout₁ (Or.inl (Or.inl (Or.inr h))))
      · exact hRfI (hout₁ (Or.inl (Or.inr h)))
      · exact hRf₂ h
    have hfd : RegRen.FreshD Rf (DNode.e _ _ D₂) :=
      DNode.freshD_of Rf _ hcc₂ (D₂.regionsIn_of_inputs hcc₂ hRfin)
    obtain ⟨D', -, hcc', hW, -, -, hMA⟩ := lem_mustagree_rename_region R Rf D₂ hcc₂ hfd
    -- the redex's T-LetRegion: `R ∉ dom Θ`; D-LetRegion: `R_f ∉ dom Θ`
    have hΘR : Θ R = none := by
      obtain ⟨Jr, Dr, hre, -⟩ := D₁.redex_inputs_of_ctx E' r he₁
      rw [hr] at hre
      cases Dr with
      | tRegion _ _ _ _ _ _ _ _ _ _ _ _ _ hdom => cases hre; exact hdom
      | _ => simp at hre
    have hΘRf : Θ Rf = none := (B.freshRegions_fresh Rf (by rw [hfR]; exact List.mem_singleton_self _)).2.2.2.2
    have hθ : RegRen.theta R Rf Θ = Θ := by
      simp only [RegRen.theta, hΘR]; exact Function.update_eq_self_iff.2 hΘRf.symm
    have hle : ThetaLe Θ (Function.update Θ Rf (some τ)) := by
      intro R' τ' h
      have hne : R' ≠ Rf := by rintro rfl; rw [hΘRf] at h; cases h
      rw [Function.update_of_ne hne]; exact h
    have hJ : RegRen.judg R Rf ⟨Function.update Γ x (some ⟨τ₁, l⟩), Sg ∪ {l}, C, A₁, N₁, U₁, Ao, No, Uo, e₂, t⟩ =
        ⟨Function.update Γ x (some ⟨τ₁, l⟩), (Renaming.region R Rf).locSet Sg ∪ {l},
          (Renaming.region R Rf).cenv C, (Renaming.region R Rf).aenv A₁, (Renaming.region R Rf).locSet N₁,
          (Renaming.region R Rf).locSet U₁, (Renaming.region R Rf).aenv Ao, (Renaming.region R Rf).locSet No,
          (Renaming.region R Rf).locSet Uo, e₂, (Renaming.region R Rf).lty t⟩ := by
      simp only [RegRen.judg]
      rw [RegRen.tenv_update, RegRen.tenv_self hRin.1,
        show RegRen.lty R Rf ⟨τ₁, l⟩ = ⟨τ₁, l⟩ from LTy.mapLoc_self (RegRen.loc_self hRl),
        RegRen.expr_self hR₂]
      have hS : RegRen.locSet R Rf (Sg ∪ {l}) = RegRen.locSet R Rf Sg ∪ {l} := by
        simp only [RegRen.locSet, setImage, Set.image_union, Set.image_singleton, RegRen.loc_self hRl]
      rw [hS]; rfl
    revert hcc' hW hMA; revert D'; rw [hθ]; intro D' hcc' hW hMA
    -- read at `Θ[R_f ↦ τ]` (lem:world-weaken: `R_f` is bound nowhere in `e₂`)
    obtain ⟨D₄, -, hW₄, hMA₄, hcc₄⟩ := HasType.worldWeaken_facts hle (HasType.cast hJ D') (fun R' h₁ h₂ hb => by
      have hR' : R' = Rf := by
        by_contra hne; rw [Function.update_of_ne hne, h₁] at h₂; cases h₂
      subst hR'
      exact hRf₂ (Expr.regionBinders_mem_regions hb))
    refine ⟨D₄, hcc₄ (HasType.cast_cc hJ D' hcc'), ?_, ?_, fun L Lf h => by cases h⟩
    · rw [hW₄, HasType.traces_cast, hW]; rfl
    · rw [hMA₄, HasType.mustAgree_cast, hMA]; rfl

end

/-! ### Weakening `Σ` and `C` -/

/-- The carried continuation, weakened: lem:weaken-gs to `Σ₁` (the `Γ` is
unchanged) and then lem:weaken-c to `C₁`, keeping clause-completeness, `W` and
`MustAgree`. lem:weaken-c's key and value restrictions are read at the
weakened derivation's nodes through lem:weaken-gs's correspondence
(`CRootOK.of_fresh_corr`), which keeps every `C`, subject and located type:
`hadd` asks them of the given derivation's own nodes.
`hadd`'s T-App clause quantifies over the node's own `Θn` (nodes under a
T-LetRegion read an extended `Θ`; as in `CRootOK.of_fresh_corr`,
LEKeyRestrict). -/
theorem le_carry_weaken {Γ : TEnv} {Sg Sg₁ : LocSet} {C C₁ : CEnv} {A : AEnv} {N U : LocSet} {A' : AEnv}
    {N' U' : LocSet} {e : Expr} {t : LTy} (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', e, t⟩)
    (hcc : D.ClauseComplete) (hS : Sg ⊆ Sg₁) (havS : ∀ l ∈ Sg₁, l ∉ Sg → l.Avoids e)
    (hsub : ∀ k le, C k = some le → C₁ k = some le)
    (havoid : ∀ k le, C₁ k = some le → C k = none →
      k.Avoids e ∧ (∀ l ∈ le.locs, l.Avoids e) ∧ ∀ R ∈ le.bareRegions, R ∉ e.boundRegions)
    (hadd : ∀ k le, C₁ k = some le → C k = none →
      k.atom ∉ C.atoms ∧ k.atom ∉ e.atoms ∧
      ∀ Θn a J (D' : HasType DD FD Θn J), (DNode.e _ _ D).subAt a = some (.e _ J D') → (DNode.e _ J D').rule = .tApp →
        ∀ πc, PathOf DD J.t.ty πc → πc ≠ [] → le.pred ≠ some ⟨J.t.loc.atom, J.t.loc.pos.extend πc⟩) :
    ∃ D' : HasType DD FD Θ ⟨Γ, Sg₁, C₁, A, N, U, A', N', U', e, t⟩,
      D'.ClauseComplete ∧ tracesW D'.traces = tracesW D.traces ∧ D'.mustAgree = D.mustAgree := by
  obtain ⟨Dg, cg⟩ := lem_weaken_gs D (fun _ _ h => h) hS (fun _ _ h h' => by rw [h'] at h; cases h) havS
  have kg : KeepsKeys D Dg := (cg.shapeK fun r J => by cases r <;> simp [Judg.keyOf, wkJ]).keepsKeys
  have hroot : CRootOK C₁ (DNode.e _ _ Dg) :=
    CRootOK.of_fresh_corr cg (fun J => ⟨rfl, rfl, rfl⟩) hadd
  obtain ⟨Dc, -, kc⟩ := lem_weaken_c_keeps Dg hsub havoid hroot
  exact ⟨Dc, kc.cc (kg.cc hcc), kc.W.trans kg.W, kc.mustAgree.trans kg.mustAgree⟩

end SoCal
