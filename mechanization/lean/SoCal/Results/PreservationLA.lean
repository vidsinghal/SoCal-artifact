/-
lem:preservation-la (Preservation: D-LetLoc-After). The shape follows
lem:preservation-lt: typing by lem:letloc-rename at the continuation, the
package items read off the renamed components, and store well-formedness by
`StoreWF.after`. The written-index bound (†) at `R.π` is `la_dagger_root` at
`π = ε` and `la_dagger_deep` otherwise, the latter fed by lem:future-claim,
lem:live-prefix and lem:field-projection at `D_root`; lem:family-frontier and
lem:advance-claim-below are read there as well, all through `Rooted.node`.
-/
import SoCal.Results.StoreAfter
import SoCal.Results.PreservationLT
import SoCal.Results.LivePrefix

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### The renamed where-block components -/

namespace AtomRen
variable {L Lf : Atom}

theorem cenv_after {C : CEnv} {ρ : Pos} {L' : Atom} {τ' : Ty} (h : L ∉ C.atoms) (hf : Lf ∉ C.atoms)
    (hL' : L' ≠ L) :
    AtomRen.cenv L Lf (Function.update C ⟨L, ρ⟩ (some (.after ⟨τ', ⟨L', ρ⟩⟩))) =
      Function.update C ⟨Lf, ρ⟩ (some (.after ⟨τ', ⟨L', ρ⟩⟩)) := by
  have hk : ∀ l le, C l = some le → l.atom ≠ L := fun l le hl he => h ⟨l, le, hl, Or.inl he⟩
  have hkf : ∀ l le, C l = some le → l.atom ≠ Lf := fun l le hl he => hf ⟨l, le, hl, Or.inl he⟩
  unfold AtomRen.cenv
  rw [mapKeys_update]
  · rw [show mapKeys (loc L Lf) (LocExpr.mapLocs (loc L Lf) id) C = AtomRen.cenv L Lf C from rfl,
      cenv_self' h]
    congr 1
    · simp [AtomRen.loc, Loc.mapAtom, Atom.rename]
    · simp [LocExpr.mapLocs, LTy.mapLoc, loc_self' (show (⟨L', ρ⟩ : Loc).atom ≠ L from hL')]
  · intro a₁ a₂ h₁ h₂ he
    have key : ∀ a, (Function.update C ⟨L, ρ⟩ (some (.after ⟨τ', ⟨L', ρ⟩⟩)) a).isSome →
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

theorem locSet_after {N : LocSet} {ρ : Pos} (h : L ∉ LocSet.atoms N) :
    AtomRen.locSet L Lf (N ∪ {l : Loc | l.atom = L ∧ l.pos.region = ρ.region ∧
        InDesc DD Θ ρ.region ρ.path l.pos.path}) =
      N ∪ {l : Loc | l.atom = Lf ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path} := by
  ext l
  constructor
  · rintro ⟨l₀, hl₀ | ⟨ha, hr, hd⟩, rfl⟩
    · have hne : l₀.atom ≠ L := fun he => h ⟨l₀, hl₀, he⟩
      rw [AtomRen.loc_self' hne]; exact Or.inl hl₀
    · obtain ⟨la, lq⟩ := l₀
      simp only at ha; subst ha
      exact Or.inr ⟨by simp [AtomRen.loc, Loc.mapAtom, Atom.rename], hr, hd⟩
  · rintro (hl | ⟨ha, hr, hd⟩)
    · by_cases hne : l.atom = L
      · exact absurd ⟨l, hl, hne⟩ h
      · exact ⟨l, Or.inl hl, AtomRen.loc_self' hne⟩
    · refine ⟨⟨L, l.pos⟩, Or.inr ⟨rfl, hr, hd⟩, ?_⟩
      obtain ⟨la, lq⟩ := l
      simp only at ha; subst ha
      simp [AtomRen.loc, Loc.mapAtom, Atom.rename]

end AtomRen

section Names
variable {a : Atom}

theorem afterN_atoms {N : LocSet} {R : Region} {π : Path} :
    LocSet.atoms (N ∪ {l : Loc | l.atom = a ∧ l.pos.region = R ∧ InDesc DD Θ R π l.pos.path}) ⊆
      LocSet.atoms N ∪ {a} := by
  rintro x ⟨l, hl | ⟨ha, -⟩, rfl⟩
  · exact Or.inl ⟨l, hl, rfl⟩
  · exact Or.inr ha

theorem afterN_regions {N : LocSet} {R : Region} {π : Path} :
    LocSet.regions (N ∪ {l : Loc | l.atom = a ∧ l.pos.region = R ∧ InDesc DD Θ R π l.pos.path}) ⊆
      LocSet.regions N ∪ {R} := by
  rintro x ⟨l, hl | ⟨-, hr, -⟩, rfl⟩
  · exact Or.inl ⟨l, hl, rfl⟩
  · exact Or.inr hr

end Names

/-- A derivation of a `letloc … after` subject ends in T-LetLoc-After, and the
entry it adds for its continuation is the subject's own. -/
theorem DNode.after_entry {J₀ : Judg} (D₀ : HasType DD FD Θ J₀) {l : Loc} {t : LTy} {e : Expr}
    (he : J₀.e = .letloc l (.after t) e) :
    (DNode.e _ J₀ D₀).rule = .tAfter ∧ (DNode.e _ J₀ D₀).letlocEntry = some (l, .after t) := by
  cases D₀ <;> cases he
  exact ⟨rfl, rfl⟩

/-! ### lem:preservation-la -/

/-- lem:preservation-la with the reduct's components the document names:
`ρ` the atom renaming `L ↦ L_f`, `N'' = N ∪ {L_f^{R.π.π_c} | π_c ∈ paths(typeAt(τ_R, π))}`,
`Σ'' = Σ`, `U'' = U`, `C'' = C ∪ {L_f^{R.π} ↦ (after τ'@L'^{R.π})}` and
`A'' = A[R ↦ A(R)[desc(R.π) := L_f]]` (`LAStmt` leaves
them existential). -/
theorem lem_preservation_la_package (b : Boot) :
  ∀ {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {Ao : AEnv} {No Uo : LocSet}
    {L L' : Atom} {ρ : Pos} {τ' : Ty} {e : Expr} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e, t⟩)
    {S : Store} {M : MEnv} {Ntgt Utgt : LocSet} {F : Ctx}, ConfigHyps DD FD Θ b D S M Ntgt Utgt F →
    (∀ l ∈ Ntgt, l.atom ≠ L) →
    ∀ {Lf : Atom} {c c' : Cursor} (hc : MRes DD Θ M ⟨L', ρ⟩ c) (Dv : VWF DD S ρ c τ' c')
      (hfresh : FreshAtomDyn FD M (.letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e) Lf)
      {e' : Expr} (hred : e' = e.openAtom L Lf) (hwo : WriteOnce S),
    (∀ l ∈ Ntgt, l.atom ≠ Lf) →
    WholeFresh (DD := DD) (FD := FD) (whole := Ctx.hole.fill (.letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e)) F (.letLocAfter Θ S M L L' ρ τ' e Lf c c' hc Dv hfresh hred hwo) →
    (BStep.letLocAfter (DD := DD) (FD := FD) (whole := Ctx.hole.fill (.letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e))
        Θ S M L L' ρ τ' e Lf c c' hc Dv hfresh hred hwo).renaming = .atom L Lf ∧
    PackageWith DD FD Θ b D Ntgt Utgt S M F .hole
      (.letLocAfter Θ S M L L' ρ τ' e Lf c c' hc Dv hfresh hred hwo)
      (fun Sg'' C'' A'' N'' U'' _ _ => Sg'' = Sg ∧ U'' = U ∧
        C'' = Function.update C ⟨Lf, ρ⟩ (some (.after ⟨τ', ⟨L', ρ⟩⟩)) ∧
        N'' = N ∪ {l | l.atom = Lf ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path} ∧
        ∀ Fm, A ρ.region = some (.started Fm) →
          A'' = A.set ρ.region (.started (famDescUpdate DD Θ Fm ρ.region ρ.path Lf))) := by
  intro Γ Sg C A N U Ao No Uo L L' ρ τ' e t D S M Ntgt Utgt Fx hyp hNL Lf c c' hc Dv hfresh e' hred hwo hNLf hWFB
  refine ⟨rfl, ?_⟩
  obtain ⟨hinv, hset, hgr, _hΓ, hsb, ⟨Droot, hrt, hcc, hsortR⟩, hM⟩ := hyp
  obtain rfl : e' = AtomRen.expr L Lf e := hred.trans (hsb.openAtom_eq Lf)
  have hWF : Lf ∉ (Fx.fill (Expr.letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e)).atoms := hWFB.1 Lf (by simp [BStep.freshAtoms])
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
  obtain ⟨pJ, Jn, hJ, -, -, hJin, -, -, hNR, hUR, -, hobsR, hswfR, houtR, hsbR, J₀, D₀, hJn, he₀, -, -, hdesc⟩ :=
    Rooted.node hrt hinv.2.2.1
  -- the redex's names
  have hLw : L ∈ (Expr.letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e).atoms := by
    simp [Expr.atoms, Expr.locs, locAtoms]
  have hRw : ρ.region ∈ (Expr.letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e).regions := by
    simp [Expr.regions, Expr.locs, locRegions]
  have hL'w : L' ∈ (Expr.letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e).atoms := by
    simp [Expr.atoms, Expr.locs, LocExpr.locs, locAtoms]
  have hwA : ∀ a ∈ (Expr.letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e).atoms, a = L ∨ a = L' ∨ a ∈ e.atoms := by
    intro a ha
    by_cases h1 : a = L
    · exact Or.inl h1
    by_cases h2 : a = L'
    · exact Or.inr (Or.inl h2)
    refine Or.inr (Or.inr ?_)
    simp only [Expr.atoms, Expr.locs, LocExpr.locs, locAtoms, List.map_cons, List.map_append,
      List.mem_cons, List.mem_append] at ha ⊢
    rcases ha with h | (h | h) | h
    · exact absurd h h1
    · exact absurd h h2
    · simp at h
    · exact h
  have hwR : ∀ r ∈ (Expr.letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e).regions, r = ρ.region ∨ r ∈ e.regions := by
    intro r hr
    by_cases h1 : r = ρ.region
    · exact Or.inl h1
    refine Or.inr ?_
    simp only [Expr.regions, Expr.locs, LocExpr.locs, Expr.bareRegions, LocExpr.bareRegions, locRegions,
      List.map_cons, List.map_append, List.mem_cons, List.mem_append, List.nil_append] at hr ⊢
    rcases hr with (h | (h | h) | h) | h
    · exact absurd h h1
    · exact absurd h h1
    · simp at h
    · exact Or.inl h
    · exact Or.inr h
  have heR : ∀ r ∈ e.regions, r ∈ (Expr.letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e).regions := fun r hr => by
    simp only [Expr.regions, Expr.locs, LocExpr.locs, Expr.bareRegions, LocExpr.bareRegions, locRegions,
      List.map_cons, List.map_append, List.mem_cons, List.mem_append, List.nil_append] at hr ⊢
    rcases hr with hr | hr <;> simp [hr]
  have heE : AtomRen.expr L Lf e = e.mapLocs (Loc.mapAtom (Atom.rename L Lf)) id := rfl
  have he''R : (AtomRen.expr L Lf e).regions = e.regions := by rw [heE, Expr.regions_mapAtom]
  have he''A : ∀ a ∈ e.atoms, a ≠ L → a ∈ (AtomRen.expr L Lf e).atoms := fun a ha hne => by
    rw [heE, Expr.atoms_mapAtom]; exact List.mem_map.2 ⟨a, ha, AtomRen.rename_ne hne⟩
  have hMa : ∀ a ∈ M.atoms, a ∈ MEnv.atoms (Function.update M ⟨Lf, ρ⟩ (some c')) := by
    rintro a ⟨l, hs, rfl⟩
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨l, by rw [menv_update_mono' (k := ⟨Lf, ρ⟩) hfresh.1 _ hc']; rfl, rfl⟩
  have hMr : ∀ r ∈ MEnv.regions M, r ∈ MEnv.regions (Function.update M ⟨Lf, ρ⟩ (some c')) := by
    rintro r ⟨l, hs, rfl⟩
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨l, by rw [menv_update_mono' (k := ⟨Lf, ρ⟩) hfresh.1 _ hc']; rfl, rfl⟩
  have hM''a : Lf ∈ MEnv.atoms (Function.update M ⟨Lf, ρ⟩ (some c')) := ⟨⟨Lf, ρ⟩, by simp, rfl⟩
  have hL'M : L' ∈ M.atoms ∧ ρ.region ∈ MEnv.regions M := MDef.names ⟨c, hc⟩
  have holdA : ∀ a, (a ∈ Γ.atoms ∨ a ∈ LocSet.atoms Sg ∨ a ∈ C.atoms ∨ a ∈ A.atoms ∨
      a ∈ LocSet.atoms N ∨ a ∈ LocSet.atoms U) →
      a ∈ M.atoms ∨ a ∈ (Expr.letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e).atoms ∨ a ∈ funsAtoms FD ∨
        a ∈ (Fx.fill (AtomRen.expr L Lf e)).atoms ∧ a ∈ (Fx.fill (Expr.letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e)).atoms := by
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
      r ∈ MEnv.regions M ∨ r ∈ (Expr.letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e).regions ∨
        r ∈ funsRegions FD ∨
        r ∈ (Fx.fill (AtomRen.expr L Lf e)).regions ∧ r ∈ (Fx.fill (Expr.letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e)).regions := by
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
  | tAfter _ _ _ _ _ _ _ _ _ _ _ _ τR _ F _ _ hA hS hR hτp hU hN hnonroot hbelow hfr hNo' hres hF D₂ =>
  have hccD₂ : D₂.ClauseComplete := hccD
  obtain ⟨hfrΓ, hfrSg, hfrC, hfrA, hfrN, hfrU⟩ := hfr
  have hL'L : L' ≠ L := fun he => hfrA (he ▸ AObs.loc_atom hA)
  have hL'f : L' ≠ Lf := fun he => hLfA (he ▸ AObs.loc_atom hA)
  -- item rp:typing: lem:letloc-rename at the continuation
  have hgrc : Grounded FD Γ Sg (Function.update C ⟨L, ρ⟩ (some (.after ⟨τ', ⟨L', ρ⟩⟩)))
      (A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L)))
      (N ∪ {l | l.atom = L ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path}) U M (Fx.fill (.letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e)) := by
    refine ⟨fun a ha => ?_, fun r hr => ?_⟩
    · simp only [Set.mem_union] at ha
      have key : a = L ∨ a = L' ∨ (a ∈ Γ.atoms ∨ a ∈ LocSet.atoms Sg ∨ a ∈ C.atoms ∨ a ∈ A.atoms ∨
          a ∈ LocSet.atoms N ∨ a ∈ LocSet.atoms U) := by
        rcases ha with ((((h | h) | h) | h) | h) | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · rcases cenv_update_atoms C _ _ h with (h | h) | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inl h
          · simp [LocExpr.locs, locAtoms] at h; exact Or.inr (Or.inl h)
        · rcases AEnv.atoms_set hF famDescUpdate_values h with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inl h
        · rcases afterN_atoms h with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
          · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
      rcases key with rfl | rfl | h
      · exact Or.inl (Or.inr (Ctx.atoms_fill' Fx hLw))
      · exact Or.inl (Or.inr (Ctx.atoms_fill' Fx hL'w))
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
          · simp [LocExpr.locs, locRegions, LocExpr.bareRegions] at h; exact Or.inl h
        · rw [aenv_set_regions (by rw [hF]; rfl)] at h
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · rcases afterN_regions h with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      rcases key with rfl | h
      · exact Or.inl (Or.inr (Ctx.regions_fill' Fx hRw))
      · rcases holdR r h with h | h | h | h
        exacts [Or.inl (Or.inl h), Or.inl (Or.inr (Ctx.regions_fill' Fx h)), Or.inr h, Or.inl (Or.inr h.2)]
  obtain ⟨D₀'⟩ := lem_letloc_rename (HasType.tAfter Γ Sg C A N U Ao No Uo L L' ρ τR τ' F e t hA hS hR
    hτp hU hN hnonroot hbelow ⟨hfrΓ, hfrSg, hfrC, hfrA, hfrN, hfrU⟩ hNo' hres hF D₂) rfl hccD₂ Lf
    (fun a h => Ctx.atoms_fill' Fx h) hWF hfresh.1 hfresh.2.2 hgrc
  have hNeq := AtomRen.locSet_after (DD := DD) (Θ := Θ) (N := N) (Lf := Lf) (ρ := ρ) hfrN
  have D'' : HasType DD FD Θ ⟨Γ, Sg, Function.update C ⟨Lf, ρ⟩ (some (.after ⟨τ', ⟨L', ρ⟩⟩)),
      A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path Lf)),
      N ∪ {l | l.atom = Lf ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path}, U,
      (Renaming.atom L Lf).aenv Ao,
      (Renaming.atom L Lf).locSet No, (Renaming.atom L Lf).locSet Uo ∪ ∅, AtomRen.expr L Lf e,
      (Renaming.atom L Lf).lty t⟩ :=
    D₀'.cast (by
      dsimp only
      rw [AtomRen.tenv_self' hfrΓ, AtomRen.locSet_self' hfrSg, AtomRen.cenv_after hfrC hLfC hL'L,
        AtomRen.aenv_tags hfrA hF, hNeq, AtomRen.locSet_self' hfrU, Set.union_empty]
      rfl)
  -- the family-wide results, read at `D_root`
  have hWO : WriteOnce S := hinv.1.2
  have hsubj : Jn.subject = .inl (.letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e) := by
    rw [hJn]; simp only [DNode.subject]; rw [he₀]
  have hAroot : ∃ l, AObs DD Θ Droot.1.A ⟨ρ.region, []⟩ (.loc l) := by
    obtain ⟨τF, hθF, hFdom⟩ := hsort _ F hF
    obtain ⟨L₁, hL₁⟩ := Option.isSome_iff_exists.1 ((hFdom []).2 (.nil τF))
    exact ⟨⟨L₁, ⟨ρ.region, []⟩⟩, (hobsR _ _).1 ⟨⟨τF, hθF, .nil τF⟩, Or.inr ⟨F, L₁, hF, hL₁, rfl⟩⟩⟩
  have hτJ : PosTy DD Θ ρ τ' := ⟨τR, hR, hτp⟩
  -- the entry's frontier is the traversal's end (lem:vwf-fun (1), def:front)
  have hfront₀ : front DD Θ S M N ⟨L', ρ⟩ = c' := front_of_vwf hwf hWO hM hN hc hτJ Dv
  have hfront : front DD Θ S M Droot.1.N ⟨L', ρ⟩ = c' := by rw [← hNR]; exact hfront₀
  -- (†), the written-index bound at `R.π`
  have hdagger : (c'.idx : ℤ) > S.maxIdx ρ := by
    by_cases hp : ρ.path = []
    · exact la_dagger_root hinv.2.2.1 hwf hinv.1 hsort hA hp hfront₀
    · obtain ⟨π₀, κ, hπ⟩ : ∃ π₀ κ, ρ.path = π₀ ++ [κ] := by
        rcases List.eq_nil_or_concat ρ.path with h | ⟨π₀, κ, h⟩
        · exact absurd h hp
        · exact ⟨π₀, κ, by rw [h, List.concat_eq_append]⟩
      obtain ⟨DC, j⟩ := κ
      -- the parent position's entry is pending and its projection is identified
      -- (lem:future-claim, lem:live-prefix, lem:field-projection at `D_root`)
      have hent := DNode.after_entry D₀ he₀
      rw [← hJn] at hent
      obtain ⟨Lv, cK, Kn, hKn, hrK, -, hN0, hN1, hresK, hUK, hUK', E, hE, hroot⟩ :=
        lem_future_claim hwf Droot.2 hcc hswfR hM hsortR hsbR houtR hJ hdesc hent.1 hent.2 hAroot
          (lf := ⟨L, ρ⟩) hπ
      have hρc : (⟨ρ.region, π₀⟩ : Pos).child ⟨DC, j⟩ = ρ := by
        obtain ⟨r, q⟩ := ρ; simp only at hπ; simp [Pos.child, hπ]
      have hEpos : E.pos = ⟨ρ.region, π₀⟩ := AObs.loc_pos hE
      have hroot' := hroot
      obtain ⟨-, -, r, ls, hls0, hlsr, hlinks⟩ := hroot'
      rw [hEpos] at hlinks
      obtain ⟨hlpN, hlpC, hrj⟩ := lem_live_prefix Droot.2 hcc hswfR hM (DC := DC) (j := j) hE hroot hN0
        (by rw [hρc]; exact hN1) hKn hrK hresK (by rw [hρc]; exact hUK) (by rw [hρc]; exact hUK')
        r ls hls0 hlsr hlinks
      have hEN : E ∈ Droot.1.N := by
        have := hlpN r le_rfl
        rw [hlsr, ← hEpos] at this; exact this
      have hproj := field_projection_eq (Θ := Θ) hWO hM hswfR.constraints hE hroot
        ⟨r, ls, hls0, hlsr, fun i h1 h2 => by
          obtain ⟨t', ht'⟩ := hlpC i h1 h2
          exact ⟨i, t', (by omega : i < j), ht'⟩⟩ (by rw [hρc]; exact hN1) hEpos
      rw [hρc] at hproj
      exact la_dagger_deep hinv.2.2.1 hM hwf hWO hA hR hτp hN hc Dv hπ ((hobsR _ _).2 hE)
        (by rw [hNR]; exact hEN) (by rw [hNR]; exact hN1) hproj
  have hff : ∀ πc, PathOf DD τ' πc → (c'.ix πc : ℤ) > S.maxIdx (ρ.extend πc) := by
    intro πc hπ
    by_cases hne : πc = []
    · subst hne; rw [Cursor.ix_nil, Pos.extend_nil]; exact hdagger
    · have := lem_family_frontier hwf Droot.2 hcc hinv.1 hswfR hM hsortR hsbR houtR hJ hJin hsubj
        (Or.inr ⟨τ', rfl⟩) hAroot hτJ (by rw [hfront, Cursor.ix_nil]; exact hdagger) πc hπ hne
      rwa [hfront] at this
  have hacb : ∀ Lu π'', PathOf DD τ' π'' → π'' ≠ [] → (⟨Lu, ρ.extend π''⟩ : Loc) ∈ U →
      ∀ τκ, TypeAt DD τ' π'' τκ → ∀ πe, PathOf DD τκ πe →
        (endOf DD Θ S M ⟨Lu, ρ.extend π''⟩).ix πe ≤ c'.ix (π'' ++ πe) := by
    intro Lu π'' hπ hne hU' τκ hT πe hπe
    have := (lem_advance_claim_below hwf Droot.2 hcc hinv.1 hswfR hM hsortR hsbR houtR hJ hJin hsubj
      (Or.inr ⟨τ', rfl⟩) hAroot hτJ hπ hne (by rw [← hUR]; exact hU')).2.2 τκ hT πe hπe
    rwa [hfront] at this
  -- store well-formedness at the reduct
  have hswf'' := StoreWF.after hinv.2.2.1 hM hwf hWO hA hN hU hR hτp hbelow hF hc Dv hfresh.1 hLfSg hLfC
    hLfA hLfN hLfU hff hacb
  rw [← tagsFam_eq hR hτp] at hswf''
  have hAP : AllocPos DD Θ (Function.update M ⟨Lf, ρ⟩ (some c')) = AllocPos DD Θ M :=
    ((lem_allocpos_step hM (BStep.letLocAfter (DD := DD) (FD := FD)
      (whole := .letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e) Θ S M L L' ρ τ' e Lf c c' hc Dv hfresh hred hwo)).2
      (Or.inl ⟨_, _, _, rfl, fun R τ h' => by cases h'⟩)).2
  have hCeq : (Renaming.atom L Lf).cenv C = C := AtomRen.cenv_self' hfrC
  have hAeq : (Renaming.atom L Lf).aenv A = A := AtomRen.aenv_self' hfrA
  have hCρ : C ⟨Lf, ρ⟩ = none := by
    cases h' : C ⟨Lf, ρ⟩ with
    | none => rfl
    | some le => exact absurd ⟨_, le, h', Or.inl rfl⟩ hLfC
  have hLfloc : AtomLocal (Expr.letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e)
      (BStep.letLocAfter (DD := DD) (FD := FD) (whole := .letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e)
        Θ S M L L' ρ τ' e Lf c c' hc Dv hfresh hred hwo).freshAtoms Lf := Or.inr (by simp [BStep.freshAtoms])
  refine ⟨Sg, Function.update C ⟨Lf, ρ⟩ (some (.after ⟨τ', ⟨L', ρ⟩⟩)),
    A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path Lf)),
    N ∪ {l | l.atom = Lf ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path}, U,
    (Renaming.atom L Lf).aenv Ao, D'', ⟨rfl, rfl, rfl, rfl, fun Fm hFm => by rw [hF] at hFm; cases hFm; rfl⟩,
    ?_, hsort.descUpdate hF _ _,
    AEnv.WF.atomRen hAo L Lf, ?_⟩
  swap
  · -- the sorts carried
    rintro ⟨hΘ, hMw, hSgf, hCf, hAf, hNf, hUf, hAw⟩
    have hP : {π | InDesc DD Θ ρ.region ρ.path π}.Finite := by
      refine ((pathOf_finite hwf τ').image fun πc => ρ.path ++ πc).subset ?_
      intro π hπ
      obtain ⟨πc, hπc, rfl⟩ := (inDesc_out_iff (lout := (⟨Lf, ρ⟩ : Loc)) hR hτp).1 hπ
      exact ⟨πc, hπc, rfl⟩
    refine ⟨hΘ, ⟨hMw.1.update _ _, fun l c' h' => ?_, fun l₁ l₂ h₁ h₂ ha => ?_⟩, hSgf, hCf.update _ _,
      hAf.update _ _, hNf.union (fiber_finite Lf ρ.region hP), hUf,
      hAw.descUpdate hF _ _⟩
    · by_cases hk : l = ⟨Lf, ρ⟩
      · subst hk
        rw [Function.update_self, Option.some.injEq] at h'; subst h'
        exact ⟨τR, τ', hR, hτp, VWF.end_isCursor hwf Dv⟩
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
      rintro l ⟨hl | ⟨ha, -, -⟩, hlt⟩
      · exact (Set.eq_empty_iff_forall_notMem.1 hset.1) l ⟨hl, hlt⟩
      · exact hNLf l hlt ha
    · rintro l ⟨l₀, hl₀, rfl⟩; exact hset.2 l₀ hl₀
  case grounded =>
    refine ⟨fun a ha => ?_, fun r hr => ?_⟩
    · simp only [Set.mem_union] at ha
      have key : a = Lf ∨ a = L' ∨ (a ∈ Γ.atoms ∨ a ∈ LocSet.atoms Sg ∨ a ∈ C.atoms ∨ a ∈ A.atoms ∨
          a ∈ LocSet.atoms N ∨ a ∈ LocSet.atoms U) := by
        rcases ha with ((((h | h) | h) | h) | h) | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · rcases cenv_update_atoms C _ _ h with (h | h) | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inl h
          · simp [LocExpr.locs, locAtoms] at h; exact Or.inr (Or.inl h)
        · rcases AEnv.atoms_set hF famDescUpdate_values h with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inl h
        · rcases afterN_atoms h with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
          · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
      rcases key with rfl | rfl | h
      · exact Or.inl (Or.inl hM''a)
      · exact Or.inl (Or.inl (hMa _ hL'M.1))
      · have haL : a ≠ L := by
          rintro rfl
          rcases h with h | h | h | h | h | h
          exacts [hfrΓ h, hfrSg h, hfrC h, hfrA h, hfrN h, hfrU h]
        rcases holdA a h with h | h | h | h
        · exact Or.inl (Or.inl (hMa a h))
        · rcases hwA a h with rfl | rfl | h
          · exact absurd rfl haL
          · exact Or.inl (Or.inl (hMa _ hL'M.1))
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
          · simp [LocExpr.locs, locRegions, LocExpr.bareRegions] at h; exact Or.inl h
        · rw [aenv_set_regions (by rw [hF]; rfl)] at h
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · rcases afterN_regions h with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inl h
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
        (by rw [aenv_set_regions (by rw [hF]; rfl)]; exact fun x hx => Or.inl hx) afterN_regions
        (menv_update_regions' M _ _)⟩
    · intro x hx
      rcases cenv_update_regions C _ _ hx with (h | h) | h
      · exact Or.inl h
      · exact Or.inr h
      · simp [LocExpr.locs, locRegions, LocExpr.bareRegions] at h; exact Or.inr h
    · intro l le h
      by_cases hk : l = ⟨Lf, ρ⟩
      · subst hk; rw [Function.update_self, Option.some.injEq] at h; subst h
        refine Or.inr ⟨(fun R τ h' => by cases h'), fun t ht => ?_⟩
        simp only [LocExpr.ltys, List.mem_singleton] at ht; subst ht
        exact ⟨τR, hR, hτp.pathOf, hτp⟩
      · rw [Function.update_of_ne hk] at h; exact Or.inl ⟨l, h⟩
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
    simp only [PendUp, DNode.inN]
    ext l
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    rw [inDesc_out_iff (lout := (⟨Lf, ρ⟩ : Loc)) hR hτp]
    constructor
    · rintro (h | ⟨ha, hr, π, hπ, hp⟩)
      · exact Or.inl h
      · exact Or.inr ⟨ha, hr, τ', π, hτJ, hπ, hp⟩
    · rintro (h | ⟨ha, hr, τ₁, π, hτ₁, hπ, hp⟩)
      · exact Or.inl h
      · obtain rfl := PosTy.functional hτ₁ hτJ
        exact Or.inr ⟨ha, hr, π, hπ, hp⟩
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
    · rcases h with h | ⟨ha, hr, -⟩
      · exact absurd h h'
      · exact ⟨ha ▸ hLfloc, Or.inl (hr ▸ hRw)⟩
    · by_cases hk : l = ⟨Lf, ρ⟩
      · subst hk
        rw [Function.update_self, Option.some.injEq] at h; subst h
        refine ⟨⟨hLfloc, Or.inl hRw⟩, fun l' hl' => ?_, fun R' hR' => by simp [LocExpr.bareRegions] at hR'⟩
        simp only [LocExpr.locs, List.mem_singleton] at hl'; subst hl'
        exact ⟨Or.inl hL'w, Or.inl hRw⟩
      · rw [Function.update_of_ne hk, h'] at h; cases h
    · by_cases hr : R' = ρ.region
      · subst hr; rw [hF] at h'; cases h'
      · simp only [AEnv.set, Function.update_of_ne hr, h'] at h; cases h
    · rcases (obs_apA (DD := DD) (lout := (⟨Lf, ρ⟩ : Loc)) hR hτp hF q _).1 h₁ with ⟨hq, he⟩ | ⟨-, hoA⟩
      · cases he
        exact ⟨Or.inl (outPos_region hq ▸ hRw), hLfloc⟩
      · exact absurd (Obs.loc.inj (AObs.functional hoA h₂)) hne
    · exact absurd (Obs.loc.inj (AObs.functional h₁ h₂)) hne

/-- lem:preservation-la as the skeleton states it (`LAStmt`): the package, its
components left existential. -/
theorem lem_preservation_la (b : Boot) : LAStmt DD FD Θ b := by
  intro Γ Sg C A N U Ao No Uo L L' ρ τ' e t D S M Ntgt Utgt Fx hyp hNL Lf c c' hc Dv hfresh e' hred hwo hNLf hWFB
  exact PackageWithV.toAtV DD FD Θ (lem_preservation_la_package b D hyp hNL hc Dv hfresh hred hwo hNLf hWFB).2

end SoCal
