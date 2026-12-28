/-
lem:preservation-lf (Preservation: D-LetLoc-Advance-Field). The shape follows
lem:preservation-lt: typing by lem:letloc-rename at the continuation, the
package items read off the renamed components, store well-formedness by
`StoreWF.field`, adequacy by `Adequate.letloc`.
-/
import SoCal.Results.StoreField
import SoCal.Results.PreservationLT

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

namespace AtomRen
variable {L Lf : Atom}

theorem cenv_field {C : CEnv} {ρ : Pos} {L' L₀ : Atom} {K : Con} {j : ℕ} {τ' : Ty} (h : L ∉ C.atoms)
    (hf : Lf ∉ C.atoms) (hL' : L' ≠ L) (hL₀ : L₀ ≠ L) :
    AtomRen.cenv L Lf (Function.update C ⟨L, ρ⟩ (some (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩))) =
      Function.update C ⟨Lf, ρ⟩ (some (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩)) := by
  have hk : ∀ l le, C l = some le → l.atom ≠ L := fun l le hl he => h ⟨l, le, hl, Or.inl he⟩
  have hkf : ∀ l le, C l = some le → l.atom ≠ Lf := fun l le hl he => hf ⟨l, le, hl, Or.inl he⟩
  unfold AtomRen.cenv
  rw [mapKeys_update]
  · rw [show mapKeys (loc L Lf) (LocExpr.mapLocs (loc L Lf) id) C = AtomRen.cenv L Lf C from rfl,
      cenv_self' h]
    congr 1
    · simp [AtomRen.loc, Loc.mapAtom, Atom.rename]
    · simp [LocExpr.mapLocs, LTy.mapLoc, loc_self' (show (⟨L', ρ⟩ : Loc).atom ≠ L from hL'),
        loc_self' (show (⟨L₀, ρ.child ⟨K, j⟩⟩ : Loc).atom ≠ L from hL₀)]
  · intro a₁ a₂ h₁ h₂ he
    have key : ∀ a, (Function.update C ⟨L, ρ⟩
        (some (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩)) a).isSome →
        a = ⟨L, ρ⟩ ∨ (a.atom ≠ L ∧ a.atom ≠ Lf) := by
      intro a ha
      by_cases hr : a = ⟨L, ρ⟩
      · exact Or.inl hr
      · rw [Function.update_of_ne hr] at ha
        obtain ⟨le, hle⟩ := Option.isSome_iff_exists.1 ha
        exact Or.inr ⟨hk a le hle, hkf a le hle⟩
    have hLL : AtomRen.loc L Lf ⟨L, ρ⟩ = ⟨Lf, ρ⟩ := by simp [AtomRen.loc, Loc.mapAtom, Atom.rename]
    rcases key a₁ h₁ with rfl | ⟨h1L, h1f⟩ <;> rcases key a₂ h₂ with rfl | ⟨h2L, h2f⟩
    · rfl
    · rw [hLL, loc_self' h2L] at he; exact absurd (congrArg Loc.atom he).symm h2f
    · rw [hLL, loc_self' h1L] at he; exact absurd (congrArg Loc.atom he) h1f
    · rwa [loc_self' h1L, loc_self' h2L] at he

theorem aenv_field {A : AEnv} {R : Region} {π : Path} {F : Path → Option Atom} (h : L ∉ A.atoms)
    (hF : A R = some (.started F)) :
    AtomRen.aenv L Lf (A.set R (.started (famUpdate F π L))) = A.set R (.started (famUpdate F π Lf)) := by
  funext R'
  by_cases hR : R' = R
  · subst hR
    simp only [AtomRen.aenv, AEnv.set, Function.update_self, Option.map_some, AtomRen.astate,
      Option.some.injEq, AState.started.injEq]
    funext π'
    by_cases hp : π' = π
    · subst hp; simp [famUpdate, Atom.rename]
    · simp only [famUpdate, Function.update_of_ne hp]
      cases hFπ : F π' with
      | none => rfl
      | some a =>
        have : a ≠ L := fun he => h ⟨R', F, π', hF, he ▸ hFπ⟩
        simp [Atom.rename, this]
  · simp only [AtomRen.aenv, AEnv.set, Function.update_of_ne hR]
    exact congrFun (aenv_self' (Lf := Lf) h) R'

theorem locSet_field {N : LocSet} {ρ : Pos} (h : L ∉ LocSet.atoms N) :
    AtomRen.locSet L Lf (N ∪ {⟨L, ρ⟩}) = N ∪ {⟨Lf, ρ⟩} := by
  unfold AtomRen.locSet setImage
  rw [Set.image_union, Set.image_singleton]
  rw [show loc L Lf '' N = AtomRen.locSet L Lf N from rfl, locSet_self' h]
  congr 2
  simp [AtomRen.loc, Loc.mapAtom, Atom.rename]

end AtomRen

/-- lem:preservation-lf with the reduct's components the document names:
`ρ` the atom renaming `L ↦ L_f`, `N'' = N ∪ {L_f^{R.π}}`, `Σ'' = Σ`, `U'' = U`,
`C'' = C ∪ {L_f^{R.π} ↦ advanceField L'^{R.π} (K,j) beyond τ'@L_0^{R.π.(K,j)}}` and
`A'' = A[R ↦ A(R)[π ↦ L_f]]` (`LFStmt` leaves them
existential). -/
theorem lem_preservation_lf_package (b : Boot) :
  ∀ {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {Ao : AEnv} {No Uo : LocSet}
    {L L' L₀ : Atom} {ρ : Pos} {K : Con} {j : ℕ} {τ' : Ty} {e : Expr} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo,
      .letloc ⟨L, ρ⟩ (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e, t⟩)
    {S : Store} {M : MEnv} {Ntgt Utgt : LocSet} {F : Ctx}, ConfigHyps DD FD Θ b D S M Ntgt Utgt F →
    (∀ l ∈ Ntgt, l.atom ≠ L) →
    ∀ {Lf : Atom} {c cK g : Cursor} (hc : MRes DD Θ M ⟨L', ρ⟩ c) (hcK : c.proj [⟨K, j⟩] = some cK)
      (Dv : VWF DD S (ρ.child ⟨K, j⟩) cK τ' g)
      (hfresh : FreshAtomDyn FD M (.letloc ⟨L, ρ⟩ (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e) Lf)
      {e' : Expr} (hred : e' = e.openAtom L Lf) (hwo : WriteOnce S),
    (∀ l ∈ Ntgt, l.atom ≠ Lf) →
    WholeFresh (DD := DD) (FD := FD) (whole := Ctx.hole.fill (.letloc ⟨L, ρ⟩ (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e)) F (.letLocField Θ S M L L' L₀ ρ K j τ' e Lf c cK g hc hcK Dv hfresh hred hwo) →
    (BStep.letLocField (DD := DD) (FD := FD) (whole := Ctx.hole.fill (.letloc ⟨L, ρ⟩ (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e))
        Θ S M L L' L₀ ρ K j τ' e Lf c cK g hc hcK Dv hfresh hred hwo).renaming = .atom L Lf ∧
    PackageWith DD FD Θ b D Ntgt Utgt S M F .hole
      (.letLocField Θ S M L L' L₀ ρ K j τ' e Lf c cK g hc hcK Dv hfresh hred hwo)
      (fun Sg'' C'' A'' N'' U'' _ _ => Sg'' = Sg ∧ U'' = U ∧
        C'' = Function.update C ⟨Lf, ρ⟩ (some (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩)) ∧
        N'' = N ∪ {⟨Lf, ρ⟩} ∧
        ∀ Fm, A ρ.region = some (.started Fm) → A'' = A.set ρ.region (.started (famUpdate Fm ρ.path Lf))) := by
  intro Γ Sg C A N U Ao No Uo L L' L₀ ρ K j τ' e t D S M Ntgt Utgt Fx hyp hNL Lf c cK g hc hcK Dv hfresh e' hred hwo hNLf hWFB
  refine ⟨rfl, ?_⟩
  obtain ⟨hinv, hset, hgr, _hΓ, hsb, ⟨Droot, hrt, hcc, hsortR⟩, hM⟩ := hyp
  obtain rfl : e' = AtomRen.expr L Lf e := hred.trans (hsb.openAtom_eq Lf)
  have hWF : Lf ∉ (Fx.fill (Expr.letloc ⟨L, ρ⟩ (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e)).atoms := hWFB.1 Lf (by simp [BStep.freshAtoms])
  have hwf : WfDecl DD := hinv.2.1
  have hccD : D.ClauseComplete := Rooted.cc hrt hcc
  have hsort : AEnv.WF DD Θ A := Rooted.awf hrt hsortR
  have hAo : AEnv.WF DD Θ Ao := D.awf_out hccD hsort
  have hNpaths : ∀ l ∈ N, RegPath DD Θ l.pos.region l.pos.path := by
    intro l hl
    obtain ⟨c, ⟨π₀, π₁, τR, τ₀, c₀, -, hp, hθ, ht, hpo, -⟩, -⟩ := hinv.2.2.1.nursery l hl
    exact ⟨τR, hθ, hp ▸ PathOf.append ht hpo⟩
  have hNo : ∀ l ∈ No, ∃ o, AObs DD Θ Ao l.pos o := fun l hl =>
    ((cor_rooted_nursery_keyed hrt hcc).2.2 hsort).2 l hl (D.pending_paths hccD hNpaths l hl)
  have hkeys : ∀ R, (A R).isSome → ∃ o, AObs DD Θ Ao ⟨R, []⟩ o := by
    intro R hR
    have hθ : (Θ R).isSome :=
      hinv.2.2.2.1 R (Or.inr (Or.inr (Or.inr (Or.inl ⟨A, by simp [invScope], hR⟩))))
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hθ
    exact AObs.defined hAo ((lem_aenv_domain_grows D hccD).1 hR) ⟨τ, hτ, .nil τ⟩
  have hout := lem_output_atoms D hccD
  obtain ⟨-, hLfSg, hLfC, hLfA, hLfN, hLfU⟩ := (lem_env_in_config (S := S) hgr).1 Lf ⟨hfresh.1, hWF, hfresh.2.2⟩
  -- the redex's names
  have hLw : L ∈ (Expr.letloc ⟨L, ρ⟩ (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e).atoms := by
    simp [Expr.atoms, Expr.locs, locAtoms]
  have hRw : ρ.region ∈ (Expr.letloc ⟨L, ρ⟩ (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e).regions := by
    simp [Expr.regions, Expr.locs, locRegions]
  have hL'w : L' ∈ (Expr.letloc ⟨L, ρ⟩ (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e).atoms := by
    simp [Expr.atoms, Expr.locs, LocExpr.locs, locAtoms]
  have hL₀w : L₀ ∈ (Expr.letloc ⟨L, ρ⟩ (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e).atoms := by
    simp [Expr.atoms, Expr.locs, LocExpr.locs, locAtoms]
  have hwA : ∀ a ∈ (Expr.letloc ⟨L, ρ⟩ (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e).atoms,
      a = L ∨ a = L' ∨ a = L₀ ∨ a ∈ e.atoms := by
    intro a ha
    by_cases h1 : a = L
    · exact Or.inl h1
    by_cases h2 : a = L'
    · exact Or.inr (Or.inl h2)
    by_cases h3 : a = L₀
    · exact Or.inr (Or.inr (Or.inl h3))
    refine Or.inr (Or.inr (Or.inr ?_))
    simp only [Expr.atoms, Expr.locs, LocExpr.locs, locAtoms, List.map_cons, List.map_append,
      List.mem_cons, List.mem_append] at ha ⊢
    rcases ha with h | (h | h | h) | h
    · exact absurd h h1
    · exact absurd h h2
    · exact absurd h h3
    · simp at h
    · exact h
  have hwR : ∀ r ∈ (Expr.letloc ⟨L, ρ⟩ (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e).regions,
      r = ρ.region ∨ r ∈ e.regions := by
    intro r hr
    by_cases h1 : r = ρ.region
    · exact Or.inl h1
    refine Or.inr ?_
    simp only [Expr.regions, Expr.locs, LocExpr.locs, Expr.bareRegions, LocExpr.bareRegions, locRegions,
      List.map_cons, List.map_append, List.mem_cons, List.mem_append, List.nil_append, Pos.child] at hr ⊢
    rcases hr with (h | (h | h | h) | h) | h
    · exact absurd h h1
    · exact absurd h h1
    · exact absurd h h1
    · simp at h
    · exact Or.inl h
    · exact Or.inr h
  have heR : ∀ r ∈ e.regions,
      r ∈ (Expr.letloc ⟨L, ρ⟩ (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e).regions := fun r hr => by
    simp only [Expr.regions, Expr.locs, LocExpr.locs, Expr.bareRegions, LocExpr.bareRegions, locRegions,
      List.map_cons, List.map_append, List.mem_cons, List.mem_append, List.nil_append] at hr ⊢
    rcases hr with hr | hr <;> simp [hr]
  have heE : AtomRen.expr L Lf e = e.mapLocs (Loc.mapAtom (Atom.rename L Lf)) id := rfl
  have he''R : (AtomRen.expr L Lf e).regions = e.regions := by rw [heE, Expr.regions_mapAtom]
  have he''A : ∀ a ∈ e.atoms, a ≠ L → a ∈ (AtomRen.expr L Lf e).atoms := fun a ha hne => by
    rw [heE, Expr.atoms_mapAtom]; exact List.mem_map.2 ⟨a, ha, AtomRen.rename_ne hne⟩
  have hMa : ∀ a ∈ M.atoms, a ∈ MEnv.atoms (Function.update M ⟨Lf, ρ⟩ (some (c.replace ⟨K, j⟩ g))) := by
    rintro a ⟨l, hs, rfl⟩
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨l, by rw [menv_update_mono' (k := ⟨Lf, ρ⟩) hfresh.1 _ hc']; rfl, rfl⟩
  have hMr : ∀ r ∈ MEnv.regions M,
      r ∈ MEnv.regions (Function.update M ⟨Lf, ρ⟩ (some (c.replace ⟨K, j⟩ g))) := by
    rintro r ⟨l, hs, rfl⟩
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨l, by rw [menv_update_mono' (k := ⟨Lf, ρ⟩) hfresh.1 _ hc']; rfl, rfl⟩
  have hM''a : Lf ∈ MEnv.atoms (Function.update M ⟨Lf, ρ⟩ (some (c.replace ⟨K, j⟩ g))) :=
    ⟨⟨Lf, ρ⟩, by simp, rfl⟩
  have hL'M : L' ∈ M.atoms ∧ ρ.region ∈ MEnv.regions M := MDef.names ⟨c, hc⟩
  have holdA : ∀ a, (a ∈ Γ.atoms ∨ a ∈ LocSet.atoms Sg ∨ a ∈ C.atoms ∨ a ∈ A.atoms ∨
      a ∈ LocSet.atoms N ∨ a ∈ LocSet.atoms U) →
      a ∈ M.atoms ∨ a ∈ (Expr.letloc ⟨L, ρ⟩ (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e).atoms ∨
        a ∈ funsAtoms FD ∨
        a ∈ (Fx.fill (AtomRen.expr L Lf e)).atoms ∧ a ∈ (Fx.fill (Expr.letloc ⟨L, ρ⟩ (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e)).atoms := by
    intro a h
    have : a ∈ Γ.atoms ∪ LocSet.atoms Sg ∪ C.atoms ∪ A.atoms ∪ LocSet.atoms N ∪ LocSet.atoms U := by
      simp only [Set.mem_union]
      rcases h with h | h | h | h | h | h
      exacts [Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))), Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))),
        Or.inl (Or.inl (Or.inl (Or.inr h))), Or.inl (Or.inl (Or.inr h)), Or.inl (Or.inr h), Or.inr h]
    rcases (Grounded.split Fx (AtomRen.expr L Lf e) hgr).1 a this with ((h | h) | h) | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]
  have holdR : ∀ r, (r ∈ Γ.regions ∨ r ∈ LocSet.regions Sg ∨ r ∈ C.regions ∨ r ∈ A.regionsOcc ∨
      r ∈ LocSet.regions N ∨ r ∈ LocSet.regions U) →
      r ∈ MEnv.regions M ∨
        r ∈ (Expr.letloc ⟨L, ρ⟩ (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e).regions ∨
        r ∈ funsRegions FD ∨
        r ∈ (Fx.fill (AtomRen.expr L Lf e)).regions ∧ r ∈ (Fx.fill (Expr.letloc ⟨L, ρ⟩ (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e)).regions := by
    intro r h
    have : r ∈ Γ.regions ∪ LocSet.regions Sg ∪ C.regions ∪ A.regionsOcc ∪ LocSet.regions N ∪
        LocSet.regions U := by
      simp only [Set.mem_union]
      rcases h with h | h | h | h | h | h
      exacts [Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))), Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))),
        Or.inl (Or.inl (Or.inl (Or.inr h))), Or.inl (Or.inl (Or.inr h)), Or.inl (Or.inr h), Or.inr h]
    rcases (Grounded.split Fx (AtomRen.expr L Lf e) hgr).2 r this with ((h | h) | h) | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]
  cases D with
  | tAdvField _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F _ _ hA hN hS hU hty hchain hfr hNo' hres hF D₂ =>
  have hccD₂ : D₂.ClauseComplete := hccD
  obtain ⟨hfrΓ, hfrSg, hfrC, hfrA, hfrN, hfrU⟩ := hfr
  have hL'L : L' ≠ L := fun he => hfrA (he ▸ AObs.loc_atom hA)
  have hL'f : L' ≠ Lf := fun he => hLfA (he ▸ AObs.loc_atom hA)
  have hL₀L : L₀ ≠ L := fun he => hfrSg ⟨_, hS, he⟩
  have hL₀M : L₀ ∈ M.atoms := (hinv.2.2.1.complete _ hS).1.names.1
  obtain ⟨τR, hR, hPρ⟩ := hA.1
  obtain ⟨τp, hτp⟩ := hPρ.typeAt
  -- item rp:typing: lem:letloc-rename at the continuation
  have hgrc : Grounded FD Γ Sg
      (Function.update C ⟨L, ρ⟩ (some (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩)))
      (A.set ρ.region (.started (famUpdate F ρ.path L))) (N ∪ {⟨L, ρ⟩}) U M (Fx.fill (.letloc ⟨L, ρ⟩ (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e)) := by
    refine ⟨fun a ha => ?_, fun r hr => ?_⟩
    · simp only [Set.mem_union] at ha
      have key : a = L ∨ a = L' ∨ a = L₀ ∨ (a ∈ Γ.atoms ∨ a ∈ LocSet.atoms Sg ∨ a ∈ C.atoms ∨
          a ∈ A.atoms ∨ a ∈ LocSet.atoms N ∨ a ∈ LocSet.atoms U) := by
        rcases ha with ((((h | h) | h) | h) | h) | h
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · rcases cenv_update_atoms C _ _ h with (h | h) | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inl h
          · simp [LocExpr.locs, locAtoms] at h
            rcases h with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
        · rcases AEnv.atoms_set hF famUpdate_values h with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
          · exact Or.inl h
        · rcases h with ⟨l, hl | hl, rfl⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, hl, rfl⟩)))))))
          · exact Or.inl (by rw [Set.mem_singleton_iff.1 hl])
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
      rcases key with rfl | rfl | rfl | h
      · exact Or.inl (Or.inr (Ctx.atoms_fill' Fx hLw))
      · exact Or.inl (Or.inr (Ctx.atoms_fill' Fx hL'w))
      · exact Or.inl (Or.inr (Ctx.atoms_fill' Fx hL₀w))
      · rcases holdA a h with h | h | h | h
        exacts [Or.inl (Or.inl h), Or.inl (Or.inr (Ctx.atoms_fill' Fx h)), Or.inr h, Or.inl (Or.inr h.2)]
    · simp only [Set.mem_union] at hr
      have key : r = ρ.region ∨ (r ∈ Γ.regions ∨ r ∈ LocSet.regions Sg ∨ r ∈ C.regions ∨
          r ∈ A.regionsOcc ∨ r ∈ LocSet.regions N ∨ r ∈ LocSet.regions U) := by
        rcases hr with ((((h | h) | h) | h) | h) | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · rcases cenv_update_regions C _ _ h with (h | h) | h
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inl h
          · simp [LocExpr.locs, locRegions, LocExpr.bareRegions, Pos.child] at h; exact Or.inl h
        · rw [aenv_set_regions (by rw [hF]; rfl)] at h
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · rcases h with ⟨l, hl | hl, rfl⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, hl, rfl⟩)))))
          · exact Or.inl (by rw [Set.mem_singleton_iff.1 hl])
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      rcases key with rfl | h
      · exact Or.inl (Or.inr (Ctx.regions_fill' Fx hRw))
      · rcases holdR r h with h | h | h | h
        exacts [Or.inl (Or.inl h), Or.inl (Or.inr (Ctx.regions_fill' Fx h)), Or.inr h, Or.inl (Or.inr h.2)]
  obtain ⟨D₀'⟩ := lem_letloc_rename (HasType.tAdvField Γ Sg C A N U Ao No Uo L L' L₀ ρ K j τ' F e t hA hN hS hU
    hty hchain ⟨hfrΓ, hfrSg, hfrC, hfrA, hfrN, hfrU⟩ hNo' hres hF D₂) rfl hccD₂ Lf
    (fun a h => Ctx.atoms_fill' Fx h) hWF hfresh.1 hfresh.2.2 hgrc
  have D'' : HasType DD FD Θ ⟨Γ, Sg,
      Function.update C ⟨Lf, ρ⟩ (some (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩)),
      A.set ρ.region (.started (famUpdate F ρ.path Lf)), N ∪ {⟨Lf, ρ⟩}, U, (Renaming.atom L Lf).aenv Ao,
      (Renaming.atom L Lf).locSet No, (Renaming.atom L Lf).locSet Uo ∪ ∅, AtomRen.expr L Lf e,
      (Renaming.atom L Lf).lty t⟩ :=
    D₀'.cast (by
      dsimp only
      rw [AtomRen.tenv_self' hfrΓ, AtomRen.locSet_self' hfrSg, AtomRen.cenv_field hfrC hLfC hL'L hL₀L,
        AtomRen.aenv_field hfrA hF, AtomRen.locSet_field hfrN, AtomRen.locSet_self' hfrU, Set.union_empty]
      rfl)
  -- store well-formedness at the reduct
  have hswf'' := StoreWF.field hinv.2.2.1 hM hwf hinv.1.2 hA hN hU hR hτp hty hchain hF hc hcK Dv
    hfresh.1 hLfSg hLfC hLfA hLfN hLfU
  have hAP : AllocPos DD Θ (Function.update M ⟨Lf, ρ⟩ (some (c.replace ⟨K, j⟩ g))) = AllocPos DD Θ M :=
    ((lem_allocpos_step hM (BStep.letLocField (DD := DD) (FD := FD)
      (whole := .letloc ⟨L, ρ⟩ (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e)
      Θ S M L L' L₀ ρ K j τ' e Lf c cK g hc hcK Dv hfresh hred hwo)).2
      (Or.inl ⟨_, _, _, rfl, fun R τ h' => by cases h'⟩)).2
  have hCeq : (Renaming.atom L Lf).cenv C = C := AtomRen.cenv_self' hfrC
  have hAeq : (Renaming.atom L Lf).aenv A = A := AtomRen.aenv_self' hfrA
  have hCρ : C ⟨Lf, ρ⟩ = none := by
    cases h' : C ⟨Lf, ρ⟩ with
    | none => rfl
    | some le => exact absurd ⟨_, le, h', Or.inl rfl⟩ hLfC
  have hLfloc : AtomLocal (Expr.letloc ⟨L, ρ⟩ (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e)
      (BStep.letLocField (DD := DD) (FD := FD)
        (whole := .letloc ⟨L, ρ⟩ (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e)
        Θ S M L L' L₀ ρ K j τ' e Lf c cK g hc hcK Dv hfresh hred hwo).freshAtoms Lf :=
    Or.inr (by simp [BStep.freshAtoms])
  -- the annotation is coherent: the redex is adequate
  have hcoh : (⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩ : LTy).Coherent DD Θ := hinv.subjAdeq.2.1.2.2
  refine ⟨Sg, Function.update C ⟨Lf, ρ⟩ (some (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩)),
    A.set ρ.region (.started (famUpdate F ρ.path Lf)), N ∪ {⟨Lf, ρ⟩}, U, (Renaming.atom L Lf).aenv Ao, D'',
    ⟨rfl, rfl, rfl, rfl, fun Fm hFm => by rw [hF] at hFm; cases hFm; rfl⟩, ?_, hsort.pointUpdate hF ⟨τR, hR, hPρ⟩ Lf, AEnv.WF.atomRen hAo L Lf, ?_⟩
  swap
  · -- the sorts carried
    rintro ⟨hΘ, hMw, hSgf, hCf, hAf, hNf, hUf, hAw⟩
    refine ⟨hΘ, ⟨hMw.1.update _ _, fun l c' h' => ?_, fun l₁ l₂ h₁ h₂ ha => ?_⟩, hSgf, hCf.update _ _,
      hAf.update _ _, hNf.union (Set.finite_singleton _), hUf, hAw.pointUpdate hF ⟨τR, hR, hPρ⟩ Lf⟩
    · by_cases hk : l = ⟨Lf, ρ⟩
      · subst hk
        rw [Function.update_self, Option.some.injEq] at h'; subst h'
        refine ⟨τR, τp, hR, hτp, IsCursor.replace (MRes.isCursor hM hc hR hτp) ?_ fun τκ hτκ => ?_⟩
        · rw [Cursor.sub_of_proj hcK]; rfl
        · obtain rfl := TypeOfField.functional hτκ hty
          exact VWF.end_isCursor hwf Dv
      · rw [Function.update_of_ne hk] at h'; exact hMw.2.1 l c' h'
    · by_cases hk₁ : l₁ = ⟨Lf, ρ⟩ <;> by_cases hk₂ : l₂ = ⟨Lf, ρ⟩
      · rw [hk₁, hk₂]
      · rw [Function.update_of_ne hk₂] at h₂
        exact absurd ⟨l₂, h₂, by rw [← ha, hk₁]⟩ hfresh.1
      · rw [Function.update_of_ne hk₁] at h₁
        exact absurd ⟨l₁, h₁, by rw [ha, hk₂]⟩ hfresh.1
      · rw [Function.update_of_ne hk₁] at h₁; rw [Function.update_of_ne hk₂] at h₂
        exact hMw.2.2 l₁ l₂ h₁ h₂ ha
  simp only [ReductPackageAt, BStep.renaming, Ctx.fill]
  refine ⟨fun R τ h => h, fun l hl => absurd hl (Set.notMem_empty l),
    fun l _ h => by simp [BStep.lrFresh] at h, ?settled, ?grounded, ?singly, ?inv, ?senv, ?cenv₁, ?newkey,
    ?agree₁, ?agree₂, ?entries, fun R h => by simp [BStep.lrFresh] at h, fun q => Or.inl fun _ => Iff.rfl,
    fun _ _ _ _ ⟨_, _, hq⟩ => absurd (fun _ => Iff.rfl) hq, ?pend, ?fwd, ?loc⟩
  case settled =>
    have hNt : (Renaming.atom L Lf).locSet Ntgt = Ntgt :=
      AtomRen.locSet_self' fun ⟨l, hl, he⟩ => hNL l hl he
    rw [Set.union_empty]
    refine ⟨?_, ?_⟩
    · rw [hNt, Set.eq_empty_iff_forall_notMem]
      rintro l ⟨hl | hl, hlt⟩
      · exact (Set.eq_empty_iff_forall_notMem.1 hset.1) l ⟨hl, hlt⟩
      · rw [Set.mem_singleton_iff.1 hl] at hlt; exact hNLf _ hlt rfl
    · rintro l ⟨l₀, hl₀, rfl⟩; exact hset.2 l₀ hl₀
  case grounded =>
    refine ⟨fun a ha => ?_, fun r hr => ?_⟩
    · simp only [Set.mem_union] at ha
      have key : a = Lf ∨ a = L' ∨ a = L₀ ∨ (a ∈ Γ.atoms ∨ a ∈ LocSet.atoms Sg ∨ a ∈ C.atoms ∨
          a ∈ A.atoms ∨ a ∈ LocSet.atoms N ∨ a ∈ LocSet.atoms U) := by
        rcases ha with ((((h | h) | h) | h) | h) | h
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · rcases cenv_update_atoms C _ _ h with (h | h) | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inl h
          · simp [LocExpr.locs, locAtoms] at h
            rcases h with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
        · rcases AEnv.atoms_set hF famUpdate_values h with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
          · exact Or.inl h
        · rcases h with ⟨l, hl | hl, rfl⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, hl, rfl⟩)))))))
          · exact Or.inl (by rw [Set.mem_singleton_iff.1 hl])
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
      rcases key with rfl | rfl | rfl | h
      · exact Or.inl (Or.inl hM''a)
      · exact Or.inl (Or.inl (hMa _ hL'M.1))
      · exact Or.inl (Or.inl (hMa _ hL₀M))
      · have haL : a ≠ L := by
          rintro rfl
          rcases h with h | h | h | h | h | h
          exacts [hfrΓ h, hfrSg h, hfrC h, hfrA h, hfrN h, hfrU h]
        rcases holdA a h with h | h | h | h
        · exact Or.inl (Or.inl (hMa a h))
        · rcases hwA a h with rfl | rfl | rfl | h
          · exact absurd rfl haL
          · exact Or.inl (Or.inl (hMa _ hL'M.1))
          · exact Or.inl (Or.inl (hMa _ hL₀M))
          · exact Or.inl (Or.inr (Ctx.atoms_fill' Fx (he''A a h haL)))
        · exact Or.inr h
        · exact Or.inl (Or.inr h.1)
    · simp only [Set.mem_union] at hr
      have key : r = ρ.region ∨ (r ∈ Γ.regions ∨ r ∈ LocSet.regions Sg ∨ r ∈ C.regions ∨
          r ∈ A.regionsOcc ∨ r ∈ LocSet.regions N ∨ r ∈ LocSet.regions U) := by
        rcases hr with ((((h | h) | h) | h) | h) | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · rcases cenv_update_regions C _ _ h with (h | h) | h
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inl h
          · simp [LocExpr.locs, locRegions, LocExpr.bareRegions, Pos.child] at h; exact Or.inl h
        · rw [aenv_set_regions (by rw [hF]; rfl)] at h
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · rcases h with ⟨l, hl | hl, rfl⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, hl, rfl⟩)))))
          · exact Or.inl (by rw [Set.mem_singleton_iff.1 hl])
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      rcases key with rfl | h
      · exact Or.inl (Or.inl (hMr _ hL'M.2))
      · rcases holdR r h with h | h | h | h
        · exact Or.inl (Or.inl (hMr r h))
        · rcases hwR r h with rfl | h
          · exact Or.inl (Or.inl (hMr _ hL'M.2))
          · exact Or.inl (Or.inr (Ctx.regions_fill' Fx (by rw [he''R]; exact h)))
        · exact Or.inr h
        · exact Or.inl (Or.inr h.1)
  case singly => exact SinglyBound.letlocRename hsb hfresh.2.1 hfresh.2.2
  case inv =>
    refine ⟨⟨fun ev hev => by rw [hAP]; exact hinv.1.1 ev hev, hinv.1.2⟩, hwf, hswf'',
      Adequate.letloc hinv.2.2.2 (Expr.adeq_letloc_loc hinv.subjAdeq)
        (fun h => Expr.adeq_mapPos (f := AtomRen.loc L Lf) (fun _ => rfl) e h.2.2) ?_ ?_
        (by rw [aenv_set_regions (by rw [hF]; rfl)]; exact fun x hx => Or.inl hx) ?_
        (menv_update_regions' M _ _)⟩
    · intro x hx
      rcases cenv_update_regions C _ _ hx with (h | h) | h
      · exact Or.inl h
      · exact Or.inr h
      · simp [LocExpr.locs, locRegions, LocExpr.bareRegions, Pos.child] at h; exact Or.inr h
    · intro l le h
      by_cases hk : l = ⟨Lf, ρ⟩
      · subst hk; rw [Function.update_self, Option.some.injEq] at h; subst h
        refine Or.inr ⟨(fun R τ h' => by cases h'), fun t ht => ?_⟩
        simp only [LocExpr.ltys, List.mem_singleton] at ht; subst ht; exact hcoh
      · rw [Function.update_of_ne hk] at h; exact Or.inl ⟨l, h⟩
    · rintro x ⟨l, hl | hl, rfl⟩
      · exact Or.inl ⟨l, hl, rfl⟩
      · rw [Set.mem_singleton_iff.1 hl]; exact Or.inr rfl
  case senv =>
    show AtomRen.locSet L Lf Sg ⊆ Sg
    rw [AtomRen.locSet_self' hfrSg]
  case cenv₁ =>
    intro l le h
    rw [hCeq] at h
    rw [Function.update_of_ne (by rintro rfl; rw [hCρ] at h; cases h)]; exact h
  case newkey =>
    intro l le hl h'
    rw [hCeq] at h'
    by_cases hk : l = ⟨Lf, ρ⟩
    · subst hk; simp only [Function.update_self, Option.some.injEq] at hl; subst hl; exact ⟨rfl, rfl⟩
    · rw [Function.update_of_ne hk, h'] at hl; cases hl
  case agree₁ =>
    rintro ρ₀ ⟨l, ⟨l₀, hl₀, rfl⟩, rfl⟩
    obtain ⟨o, ho⟩ := hNo l₀ hl₀
    exact ⟨_, AtomRen.AObs.rename ho, AtomRen.AObs.rename ho⟩
  case agree₂ =>
    intro R' hR'
    obtain ⟨o, ho⟩ := hkeys R' hR'
    exact ⟨_, AtomRen.AObs.rename ho, AtomRen.AObs.rename ho⟩
  case entries =>
    intro R' F' π a hR' hF'
    have ha : a ∈ AEnv.atoms (AtomRen.aenv L Lf Ao) := ⟨R', F', π, hR', hF'⟩
    rw [AtomRen.aenv_atoms] at ha
    obtain ⟨a₀, ⟨R₀, F₀, π₀, hR₀, hF₀⟩, rfl⟩ := ha
    by_cases h₀ : a₀ = L
    · subst h₀
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))))
      simp [BStep.freshAtoms, AtomRen.rename_self]
    · rw [AtomRen.rename_ne h₀]
      rcases hout (Or.inl (Or.inl ⟨R₀, F₀, π₀, hR₀, hF₀⟩)) with ((((((h | h) | h) | h) | h) | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  case pend =>
    intro DB DB'' h h''
    simp only [Ctx.depth, DNode.descendLet, Option.some.injEq] at h h''
    subst h h''
    rfl
  case fwd =>
    intro n ev hn hev
    rw [List.getElem?_eq_none hn] at hev; cases hev
  case loc =>
    have hSgeq : (Renaming.atom L Lf).locSet Sg = Sg := AtomRen.locSet_self' hfrSg
    have hNeq' : (Renaming.atom L Lf).locSet N = N := AtomRen.locSet_self' hfrN
    have hUeq : (Renaming.atom L Lf).locSet U = U := AtomRen.locSet_self' hfrU
    rw [hSgeq, hNeq', hUeq, hCeq, hAeq]
    refine ⟨fun l hl => absurd hl (Set.notMem_empty l), fun l h h' => absurd h h', fun l h h' => ?_,
      fun l h h' => absurd h h', fun l le h h' => ?_, fun R' h h' => ?_, fun q l₁ l₂ h₁ h₂ hne => ?_,
      fun q l₁ l₂ h₁ h₂ hne => ?_, fun R' h h' => by rw [h'] at h; cases h⟩
    · rcases h with h | h
      · exact absurd h h'
      · rw [Set.mem_singleton_iff.1 h]; exact ⟨hLfloc, Or.inl hRw⟩
    · by_cases hk : l = ⟨Lf, ρ⟩
      · subst hk
        rw [Function.update_self, Option.some.injEq] at h; subst h
        refine ⟨⟨hLfloc, Or.inl hRw⟩, fun l' hl' => ?_, fun R' hR' => by simp [LocExpr.bareRegions] at hR'⟩
        simp only [LocExpr.locs, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hl'
        rcases hl' with rfl | rfl
        · exact ⟨Or.inl hL'w, Or.inl hRw⟩
        · exact ⟨Or.inl hL₀w, Or.inl hRw⟩
      · rw [Function.update_of_ne hk, h'] at h; cases h
    · by_cases hr : R' = ρ.region
      · subst hr; rw [hF] at h'; cases h'
      · simp only [AEnv.set, Function.update_of_ne hr, h'] at h; cases h
    · rcases (aobs_famUpdate (Lf := Lf) hF ⟨τR, hR, hPρ⟩).1 h₁ with ⟨rfl, rfl⟩ | ⟨-, hoA⟩
      · exact ⟨Or.inl hRw, hLfloc⟩
      · exact absurd (Obs.loc.inj (AObs.functional hoA h₂)) hne
    · exact absurd (Obs.loc.inj (AObs.functional h₁ h₂)) hne

/-- lem:preservation-lf as the skeleton states it (`LFStmt`): the package, its
components left existential. -/
theorem lem_preservation_lf (b : Boot) : LFStmt DD FD Θ b := by
  intro Γ Sg C A N U Ao No Uo L L' L₀ ρ K j τ' e t D S M Ntgt Utgt Fx hyp hNL Lf c cK g hc hcK Dv hfresh e' hred hwo hNLf hWFB
  exact PackageWithV.toAtV DD FD Θ (lem_preservation_lf_package b D hyp hNL hc hcK Dv hfresh hred hwo hNLf hWFB).2

end SoCal
