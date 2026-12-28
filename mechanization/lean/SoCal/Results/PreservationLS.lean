/-
lem:preservation-ls (Preservation: D-LetLoc-Start), with its complete reduct package.
-/
import SoCal.Results.StoreStart
import SoCal.Results.LetlocSingly
import SoCal.Results.LetlocRename
import SoCal.Results.RenameAtom
import SoCal.Results.PreservationCA

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### The renamed continuation's components -/

namespace AtomRen
variable {L Lf : Atom}

theorem tenv_self' {Γ : TEnv} (h : L ∉ Γ.atoms) : AtomRen.tenv L Lf Γ = Γ := by
  funext x
  cases hx : Γ x with
  | none => simp [AtomRen.tenv, hx]
  | some t => simp [AtomRen.tenv, hx, lty_self' (L := L) (Lf := Lf) (fun he => h ⟨x, t, hx, he⟩)]

theorem loc_root (R : Region) : AtomRen.loc L Lf (Loc.root L R) = Loc.root Lf R := by
  simp [AtomRen.loc, Loc.mapAtom, Loc.root, Atom.rename]

theorem cenv_start {C : CEnv} {R : Region} {τ : Ty} (h : L ∉ C.atoms) (hf : Lf ∉ C.atoms) :
    AtomRen.cenv L Lf (Function.update C (Loc.root L R) (some (.start R τ))) =
      Function.update C (Loc.root Lf R) (some (.start R τ)) := by
  have hk : ∀ l le, C l = some le → l.atom ≠ L := fun l le hl he => h ⟨l, le, hl, Or.inl he⟩
  have hkf : ∀ l le, C l = some le → l.atom ≠ Lf := fun l le hl he => hf ⟨l, le, hl, Or.inl he⟩
  have hCL : C (Loc.root L R) = none := by
    cases h' : C (Loc.root L R) with
    | none => rfl
    | some le => exact absurd rfl (hk _ le h')
  unfold AtomRen.cenv
  rw [mapKeys_update]
  · rw [show mapKeys (loc L Lf) (LocExpr.mapLocs (loc L Lf) id) C = AtomRen.cenv L Lf C from rfl,
      cenv_self' h, loc_root]
    rfl
  · intro a₁ a₂ h₁ h₂ he
    have key : ∀ a, (Function.update C (Loc.root L R) (some (.start R τ)) a).isSome →
        a = Loc.root L R ∨ (a.atom ≠ L ∧ a.atom ≠ Lf) := by
      intro a ha
      by_cases hr : a = Loc.root L R
      · exact Or.inl hr
      · rw [Function.update_of_ne hr] at ha
        obtain ⟨le, hle⟩ := Option.isSome_iff_exists.1 ha
        exact Or.inr ⟨hk a le hle, hkf a le hle⟩
    rcases key a₁ h₁ with rfl | ⟨h1L, h1f⟩ <;> rcases key a₂ h₂ with rfl | ⟨h2L, h2f⟩
    · rfl
    · rw [loc_root, loc_self' h2L] at he; exact absurd (congrArg Loc.atom he).symm h2f
    · rw [loc_root, loc_self' h1L] at he; exact absurd (congrArg Loc.atom he) h1f
    · rwa [loc_self' h1L, loc_self' h2L] at he

theorem aenv_start_fresh {A : AEnv} {R : Region} (h : L ∉ A.atoms) :
    AtomRen.aenv L Lf (A.start DD Θ R L) = A.start DD Θ R Lf := by
  funext R'
  by_cases hR : R' = R
  · subst hR
    simp only [AtomRen.aenv, AEnv.start, Function.update_self, Option.map_some, AtomRen.astate,
      Option.some.injEq, AState.started.injEq]
    funext π
    simp only [constFam]
    split_ifs <;> simp [Atom.rename]
  · simp only [AtomRen.aenv, AEnv.start, Function.update_of_ne hR]
    exact congrFun (aenv_self' (Lf := Lf) h) R'

theorem locSet_family {N : LocSet} {R : Region} (h : L ∉ LocSet.atoms N) :
    AtomRen.locSet L Lf (N ∪ rootFamily DD Θ L R) = N ∪ rootFamily DD Θ Lf R := by
  unfold AtomRen.locSet setImage
  rw [Set.image_union]
  rw [show loc L Lf '' N = AtomRen.locSet L Lf N from rfl, locSet_self' h]
  congr 1
  ext l
  constructor
  · rintro ⟨l₀, ⟨ha, hr, hp⟩, rfl⟩
    exact ⟨by simp [AtomRen.loc, Loc.mapAtom, Atom.rename, ha], hr, hp⟩
  · rintro ⟨ha, hr, hp⟩
    refine ⟨⟨L, l.pos⟩, ⟨rfl, hr, hp⟩, ?_⟩
    obtain ⟨la, lp⟩ := l
    simp only at ha; subst ha
    simp [AtomRen.loc, Loc.mapAtom, Atom.rename]

end AtomRen


/-! ### Names of the started components -/

section Names
variable {a : Atom} {R : Region} {τ : Ty}

theorem cenv_start_atoms (C : CEnv) :
    CEnv.atoms (Function.update C (Loc.root a R) (some (.start R τ))) ⊆ C.atoms ∪ {a} := by
  rintro x ⟨l, le, hl, hx⟩
  by_cases hk : l = Loc.root a R
  · subst hk
    rw [Function.update_self, Option.some.injEq] at hl; subst hl
    rcases hx with rfl | hx
    · exact Or.inr rfl
    · simp [LocExpr.locs, locAtoms] at hx
  · rw [Function.update_of_ne hk] at hl
    exact Or.inl ⟨l, le, hl, hx⟩

theorem cenv_start_regions (C : CEnv) :
    CEnv.regions (Function.update C (Loc.root a R) (some (.start R τ))) ⊆ C.regions ∪ {R} := by
  rintro x ⟨l, le, hl, hx⟩
  by_cases hk : l = Loc.root a R
  · subst hk
    rw [Function.update_self, Option.some.injEq] at hl; subst hl
    rcases hx with rfl | hx | hx
    · exact Or.inr rfl
    · simp [LocExpr.locs, locRegions] at hx
    · simp only [LocExpr.bareRegions, List.mem_singleton] at hx; exact Or.inr hx
  · rw [Function.update_of_ne hk] at hl
    exact Or.inl ⟨l, le, hl, hx⟩

theorem aenv_start_atoms (A : AEnv) : AEnv.atoms (A.start DD Θ R a) ⊆ A.atoms ∪ {a} := by
  rintro x ⟨R', F, π, hR', hF⟩
  by_cases hr : R' = R
  · subst hr
    simp only [AEnv.start, Function.update_self, Option.some.injEq, AState.started.injEq] at hR'
    subst hR'
    simp only [constFam] at hF
    split_ifs at hF
    cases hF; exact Or.inr rfl
  · simp only [AEnv.start, Function.update_of_ne hr] at hR'
    exact Or.inl ⟨R', F, π, hR', hF⟩

theorem aenv_start_regions (A : AEnv) : AEnv.regionsOcc (A.start DD Θ R a) ⊆ A.regionsOcc ∪ {R} := by
  intro x hx
  by_cases hr : x = R
  · exact Or.inr hr
  · simp only [AEnv.regionsOcc, AEnv.start, Set.mem_ofPred_eq, Function.update_of_ne hr] at hx
    exact Or.inl hx

theorem family_atoms (N : LocSet) : LocSet.atoms (N ∪ rootFamily DD Θ a R) ⊆ LocSet.atoms N ∪ {a} := by
  rintro x ⟨l, hl | ⟨ha, -, -⟩, rfl⟩
  · exact Or.inl ⟨l, hl, rfl⟩
  · exact Or.inr ha

theorem family_regions (N : LocSet) :
    LocSet.regions (N ∪ rootFamily DD Θ a R) ⊆ LocSet.regions N ∪ {R} := by
  rintro x ⟨l, hl | ⟨-, hr, -⟩, rfl⟩
  · exact Or.inl ⟨l, hl, rfl⟩
  · exact Or.inr hr

theorem menv_update_atoms (M : MEnv) (c : Cursor) :
    MEnv.atoms (Function.update M (Loc.root a R) (some c)) ⊆ M.atoms ∪ {a} := by
  rintro x ⟨l, hs, rfl⟩
  by_cases hk : l = Loc.root a R
  · subst hk; exact Or.inr rfl
  · rw [Function.update_of_ne hk] at hs; exact Or.inl ⟨l, hs, rfl⟩

theorem menv_update_regions (M : MEnv) (c : Cursor) :
    MEnv.regions (Function.update M (Loc.root a R) (some c)) ⊆ MEnv.regions M ∪ {R} := by
  rintro x ⟨l, hs, rfl⟩
  by_cases hk : l = Loc.root a R
  · subst hk; exact Or.inr rfl
  · rw [Function.update_of_ne hk] at hs; exact Or.inl ⟨l, hs, rfl⟩

theorem menv_update_mono {M : MEnv} (hM : a ∉ M.atoms) (c : Cursor) {l : Loc} {c' : Cursor}
    (h : M l = some c') : Function.update M (Loc.root a R) (some c) l = some c' := by
  rw [Function.update_of_ne (by rintro rfl; exact hM ⟨_, by rw [h]; rfl, rfl⟩)]; exact h

end Names

/-! ### Adequacy at the reduct -/

/-- Adequacy carried across D-LetLoc-Start: the reduct is adequate whenever
the redex's body is; `C''`, `A''`, `N''` and `M''` add only the started region
`R`, which `Θ` types at the declared `τ`; the new `C''` entries are `start`
forms whose root agreement is `Θ(R) = τ`, and carry no located type.

Subjects are read with their binders and do not count toward coverage, so `R`
occurring in `e` does not cover `R`; the redex's own adequacy (`start R τ`
adequate: `Θ R = some τ`, `τ` declared; `hτ`, `hd`) does. The subject
hypothesis is `hsub : Expr.Adeq DD Θ e → Expr.Adeq DD Θ e''`. -/
theorem Adequate.letlocStart {b : Boot} {Γ : TEnv} {Sg : LocSet} {C C'' : CEnv} {A A'' : AEnv}
    {N N'' U : LocSet} {M M'' : MEnv} {S : Store} {e e'' : Expr} {R : Region} {τ : Ty}
    (h : Adequate DD FD Θ (invScope b Γ Sg C A N U M S e))
    (hτ : Θ R = some τ) (hd : Declared DD τ) (hsub : Expr.Adeq DD Θ e → Expr.Adeq DD Θ e'')
    (hCr : CEnv.regions C'' ⊆ CEnv.regions C ∪ {R})
    (hCv : ∀ l le, C'' l = some le → (∃ l', C l' = some le) ∨ le = .start R τ)
    (hAr : A''.regionsOcc ⊆ A.regionsOcc ∪ {R}) (hNr : LocSet.regions N'' ⊆ LocSet.regions N ∪ {R})
    (hMr : MEnv.regions M'' ⊆ MEnv.regions M ∪ {R}) :
    Adequate DD FD Θ (invScope b Γ Sg C'' A'' N'' U M'' S e'') := by
  have hreg : ∀ x ∈ (invScope b Γ Sg C'' A'' N'' U M'' S e'').compRegions FD,
      x ∈ (invScope b Γ Sg C A N U M S e).compRegions FD ∨ x = R := by
    rintro x (hx | ⟨X, hX, hx⟩ | ⟨C', hC', hx⟩ | ⟨A', hA', hx⟩ | hx | hx | ⟨M', hM', hx⟩ | hx)
    · exact Or.inl (Or.inl hx)
    · simp only [invScope, List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl | rfl
      · exact Or.inl (Or.inr (Or.inl ⟨_, by simp [invScope], hx⟩))
      · rcases hNr hx with hx | rfl
        · exact Or.inl (Or.inr (Or.inl ⟨N, by simp [invScope], hx⟩))
        · exact Or.inr rfl
      · exact Or.inl (Or.inr (Or.inl ⟨_, by simp [invScope], hx⟩))
    · simp only [invScope, List.mem_singleton] at hC'; subst hC'
      rcases hCr hx with hx | rfl
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨C, by simp [invScope], hx⟩)))
      · exact Or.inr rfl
    · simp only [invScope, List.mem_singleton] at hA'; subst hA'
      rcases hAr hx with hx | rfl
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨A, by simp [invScope], hx⟩))))
      · exact Or.inr rfl
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx)))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx))))))
    · simp only [invScope, List.mem_singleton] at hM'; subst hM'
      rcases hMr hx with hx | rfl
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M, by simp [invScope], hx⟩)))))))
      · exact Or.inr rfl
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx)))))))
  obtain ⟨h1, h2, ⟨h3s, h3b⟩, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨fun x hx => ?_, h2, ⟨fun x hx => ?_, h3b⟩, fun Rτ hRτ => ?_, h5, h6,
    fun t ht' => ?_, fun x hx => ?_, h9⟩
  · rcases hreg x hx with hx | rfl
    · exact h1 x hx
    · rw [hτ]; rfl
  · simp only [invScope, List.mem_singleton] at hx; subst hx
    exact hsub (h3s e (by simp [invScope]))
  · simp only [invScope, List.mem_singleton, exists_eq_left] at hRτ h4
    obtain ⟨l, hl'⟩ := hRτ
    rcases hCv l _ hl' with ⟨l', hl''⟩ | he
    · exact h4 Rτ ⟨l', hl''⟩
    · simp only [LocExpr.start.injEq] at he; obtain ⟨h₁, h₂⟩ := he; rw [h₁, h₂]; exact hτ
  · simp only [invScope, List.mem_singleton, exists_eq_left] at ht' h7
    rcases ht' with h | ⟨l, le, hle, htl⟩ | h
    · exact h7 t (Or.inl h)
    · rcases hCv l le hle with ⟨l', hl'⟩ | rfl
      · exact h7 t (Or.inr (Or.inl ⟨l', le, hl', htl⟩))
      · simp [LocExpr.ltys] at htl
    · exact h7 t (Or.inr (Or.inr h))
  · rcases hreg x hx with hx | rfl
    · exact h8 x hx
    · exact ⟨τ, hτ, hd⟩


/-! ### lem:preservation-ls -/

/-- lem:preservation-ls (Preservation: D-LetLoc-Start), in the case-lemma
conclusion shape (`CasePackage`). At `D_step` deriving
`letloc L^R = start R τ in e` under lem:preservation-lv's configuration
hypotheses (with the allocation sort of `D_root`'s input), discharged against
`N_tgt, U_tgt` with `N_tgt` holding no location on `L`, and the
D-LetLoc-Start contraction with fresh `L_f` (`N_tgt` holding no location on
`L_f`) and `c = 0_τ`: the reduct package holds with `ρ` the atom renaming
`L ↦ L_f`, `Θ'' = Θ`, `S'' = S`, `M'' = M ∪ {L_f^R ↦ c}`,
`e'' = e[L_f/L]`, `Σ'' = Σ`, `U'' = U`, `C'' = C ∪ {L_f^R ↦ start R τ}`,
`A'' = A[R ↦ F_{L_f}]`, `N'' = N ∪ {L_f^{R.π} | π ∈ paths(τ_R)}` and
`A''' = A_oρ`; `A''` and `A'''` are of their sort, and the configuration's
`Sorts` carry to the reduct's. -/
theorem lem_preservation_ls (b : Boot) {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {Ao : AEnv} {No Uo : LocSet} {L : Atom} {R : Region} {τ : Ty} {e : Expr} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .letloc (Loc.root L R) (.start R τ) e, t⟩)
    {S : Store} {M : MEnv} {Ntgt Utgt : LocSet}
    (hinv : WfInv DD FD Θ b Γ Sg C A N U M S (.letloc (Loc.root L R) (.start R τ) e))
    (hset : DischargedAgainst N Ntgt Utgt) (hNL : ∀ l ∈ Ntgt, l.atom ≠ L)
    {F : Ctx} (hgr : Grounded FD Γ Sg C A N U M (F.fill (.letloc (Loc.root L R) (.start R τ) e)))
    (_hΓ : LocsIn Γ Sg)
    (hsb : SinglyBound (.letloc (Loc.root L R) (.start R τ) e) FD b.L b.R)
    {Droot : Node Θ DD FD} (hrt : Rooted (Θ := Θ) (DD := DD) (FD := FD) M b.L b.R ⟨_, D⟩ Droot)
    (hcc : Droot.2.ClauseComplete) (hsort : AEnv.WF DD Θ Droot.1.A)
    {Lf : Atom} {c : Cursor} (hτ : Θ R = some τ) (hc : IsZeroCursor DD τ c)
    (hfresh : FreshAtomDyn FD M (.letloc (Loc.root L R) (.start R τ) e) Lf)
    (hWF : Lf ∉ (F.fill (.letloc (Loc.root L R) (.start R τ) e)).atoms)
    (hNLf : ∀ l ∈ Ntgt, l.atom ≠ Lf) :
    ∃ D'' : HasType DD FD Θ ⟨Γ, Sg, Function.update C (Loc.root Lf R) (some (.start R τ)),
        A.start DD Θ R Lf, N ∪ rootFamily DD Θ Lf R, U, (Renaming.atom L Lf).aenv Ao,
        (Renaming.atom L Lf).locSet No, (Renaming.atom L Lf).locSet Uo ∪ ∅, AtomRen.expr L Lf e,
        (Renaming.atom L Lf).lty t⟩,
      CasePackage b Θ _ D Ntgt Utgt S M Θ S (Function.update M (Loc.root Lf R) (some c))
        (AtomRen.expr L Lf e) F .hole (.letloc (Loc.root L R) (.start R τ) e) (AtomRen.expr L Lf e)
        (.letLocStart Θ S M L R τ e Lf c hτ hc hfresh (hsb.openAtom_eq Lf).symm)
        Sg (Function.update C (Loc.root Lf R) (some (.start R τ))) (A.start DD Θ R Lf)
        (N ∪ rootFamily DD Θ Lf R) U ((Renaming.atom L Lf).aenv Ao) ∅ D'' := by
  have hwf : WfDecl DD := hinv.2.1
  have hccD : D.ClauseComplete := Rooted.cc hrt hcc
  replace hsort : AEnv.WF DD Θ A := Rooted.awf hrt hsort
  have hAo : AEnv.WF DD Θ Ao := D.awf_out hccD hsort
  -- rp:aenv's definedness of `A_o`, as in lem:preservation-lv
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
  have hLw : L ∈ (Expr.letloc (Loc.root L R) (.start R τ) e).atoms := by
    simp [Expr.atoms, Expr.locs, locAtoms, Loc.root]
  have hRw : R ∈ (Expr.letloc (Loc.root L R) (.start R τ) e).regions := by
    simp [Expr.regions, Expr.locs, locRegions, Loc.root]
  have hwA : ∀ a ∈ (Expr.letloc (Loc.root L R) (.start R τ) e).atoms, a = L ∨ a ∈ e.atoms := by
    intro a ha
    simp only [Expr.atoms, Expr.locs, LocExpr.locs, locAtoms, List.map_cons, List.nil_append,
      List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact Or.inl rfl
    · exact Or.inr ha
  have hwR : ∀ r ∈ (Expr.letloc (Loc.root L R) (.start R τ) e).regions, r = R ∨ r ∈ e.regions := by
    intro r hr
    simp only [Expr.regions, Expr.locs, LocExpr.locs, Expr.bareRegions, LocExpr.bareRegions, locRegions,
      List.map_cons, List.nil_append, List.mem_append, List.mem_cons, List.singleton_append] at hr
    rcases hr with (rfl | hr) | rfl | hr
    · exact Or.inl rfl
    · exact Or.inr (List.mem_append_left _ hr)
    · exact Or.inl rfl
    · exact Or.inr (List.mem_append_right _ hr)
  have heA : ∀ a ∈ e.atoms, a ∈ (Expr.letloc (Loc.root L R) (.start R τ) e).atoms := fun a ha => by
    simp only [Expr.atoms, Expr.locs, LocExpr.locs, locAtoms, List.map_cons, List.nil_append,
      List.mem_cons]; exact Or.inr ha
  have heR : ∀ r ∈ e.regions, r ∈ (Expr.letloc (Loc.root L R) (.start R τ) e).regions := fun r hr => by
    simp only [Expr.regions, Expr.locs, LocExpr.locs, Expr.bareRegions, LocExpr.bareRegions, locRegions,
      List.map_cons, List.nil_append, List.mem_append, List.mem_cons] at hr ⊢
    rcases hr with hr | hr
    · exact Or.inl (Or.inr hr)
    · exact Or.inr (Or.inr hr)
  -- the reduct's names: `e[L_f/L]` carries `e`'s regions, and `e`'s atoms other than `L`
  have heE : AtomRen.expr L Lf e = e.mapLocs (Loc.mapAtom (Atom.rename L Lf)) id := rfl
  have he''R : (AtomRen.expr L Lf e).regions = e.regions := by rw [heE, Expr.regions_mapAtom]
  have he''A : ∀ a ∈ e.atoms, a ≠ L → a ∈ (AtomRen.expr L Lf e).atoms := fun a ha hne => by
    rw [heE, Expr.atoms_mapAtom]; exact List.mem_map.2 ⟨a, ha, AtomRen.rename_ne hne⟩
  have hM''a : Lf ∈ MEnv.atoms (Function.update M (Loc.root Lf R) (some c)) :=
    ⟨Loc.root Lf R, by simp, rfl⟩
  have hM''r : R ∈ MEnv.regions (Function.update M (Loc.root Lf R) (some c)) :=
    ⟨Loc.root Lf R, by simp, rfl⟩
  have hMa : ∀ a ∈ M.atoms, a ∈ MEnv.atoms (Function.update M (Loc.root Lf R) (some c)) := by
    rintro a ⟨l, hs, rfl⟩
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨l, by rw [menv_update_mono hfresh.1 c hc']; rfl, rfl⟩
  have hMr : ∀ r ∈ MEnv.regions M, r ∈ MEnv.regions (Function.update M (Loc.root Lf R) (some c)) := by
    rintro r ⟨l, hs, rfl⟩
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨l, by rw [menv_update_mono hfresh.1 c hc']; rfl, rfl⟩
  -- the old components' names, grounded by the hypothesis
  have holdA : ∀ a, (a ∈ Γ.atoms ∨ a ∈ LocSet.atoms Sg ∨ a ∈ C.atoms ∨ a ∈ A.atoms ∨
      a ∈ LocSet.atoms N ∨ a ∈ LocSet.atoms U) →
      a ∈ M.atoms ∨ a ∈ (Expr.letloc (Loc.root L R) (.start R τ) e).atoms ∨ a ∈ funsAtoms FD ∨
        a ∈ (F.fill (AtomRen.expr L Lf e)).atoms ∧ a ∈ (F.fill (.letloc (Loc.root L R) (.start R τ) e)).atoms := by
    intro a h
    have : a ∈ Γ.atoms ∪ LocSet.atoms Sg ∪ C.atoms ∪ A.atoms ∪ LocSet.atoms N ∪ LocSet.atoms U := by
      simp only [Set.mem_union]
      rcases h with h | h | h | h | h | h
      exacts [Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))), Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))),
        Or.inl (Or.inl (Or.inl (Or.inr h))), Or.inl (Or.inl (Or.inr h)), Or.inl (Or.inr h), Or.inr h]
    rcases (Grounded.split F (AtomRen.expr L Lf e) hgr).1 a this with ((h | h) | h) | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]
  have holdR : ∀ r, (r ∈ Γ.regions ∨ r ∈ LocSet.regions Sg ∨ r ∈ C.regions ∨ r ∈ A.regionsOcc ∨
      r ∈ LocSet.regions N ∨ r ∈ LocSet.regions U) →
      r ∈ MEnv.regions M ∨ r ∈ (Expr.letloc (Loc.root L R) (.start R τ) e).regions ∨
        r ∈ funsRegions FD ∨
        r ∈ (F.fill (AtomRen.expr L Lf e)).regions ∧ r ∈ (F.fill (.letloc (Loc.root L R) (.start R τ) e)).regions := by
    intro r h
    have : r ∈ Γ.regions ∪ LocSet.regions Sg ∪ C.regions ∪ A.regionsOcc ∪ LocSet.regions N ∪
        LocSet.regions U := by
      simp only [Set.mem_union]
      rcases h with h | h | h | h | h | h
      exacts [Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))), Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))),
        Or.inl (Or.inl (Or.inl (Or.inr h))), Or.inl (Or.inl (Or.inr h)), Or.inl (Or.inr h), Or.inr h]
    rcases (Grounded.split F (AtomRen.expr L Lf e) hgr).2 r this with ((h | h) | h) | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]
  cases D with
  | tStart _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA hτ' hfr hNo' hres D₂ =>
  have hccD₂ : D₂.ClauseComplete := hccD
  have hAR : A R = some .unstarted := by
    rcases hA.2 with ⟨h, -⟩ | ⟨F, L', -, -, h⟩
    exacts [h, by cases h]
  obtain ⟨hfrΓ, hfrSg, hfrC, hfrA, hfrN, hfrU⟩ := hfr
  -- item rp:typing: lem:letloc-rename at the continuation
  have hgrc : Grounded FD Γ Sg (Function.update C (Loc.root L R) (some (.start R τ))) (A.start DD Θ R L)
      (N ∪ rootFamily DD Θ L R) U M (F.fill (.letloc (Loc.root L R) (.start R τ) e)) := by
    refine ⟨fun a ha => ?_, fun r hr => ?_⟩
    · simp only [Set.mem_union] at ha
      have key : a = L ∨ (a ∈ Γ.atoms ∨ a ∈ LocSet.atoms Sg ∨ a ∈ C.atoms ∨ a ∈ A.atoms ∨
          a ∈ LocSet.atoms N ∨ a ∈ LocSet.atoms U) := by
        rcases ha with ((((h | h) | h) | h) | h) | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · rcases cenv_start_atoms C h with h | h
          exacts [Or.inr (Or.inr (Or.inr (Or.inl h))), Or.inl h]
        · rcases aenv_start_atoms A h with h | h
          exacts [Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))), Or.inl h]
        · rcases family_atoms N h with h | h
          exacts [Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))), Or.inl h]
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      rcases key with rfl | h
      · exact Or.inl (Or.inr (Ctx.atoms_fill' F hLw))
      · rcases holdA a h with h | h | h | h
        exacts [Or.inl (Or.inl h), Or.inl (Or.inr (Ctx.atoms_fill' F h)), Or.inr h, Or.inl (Or.inr h.2)]
    · simp only [Set.mem_union] at hr
      have key : r = R ∨ (r ∈ Γ.regions ∨ r ∈ LocSet.regions Sg ∨ r ∈ C.regions ∨ r ∈ A.regionsOcc ∨
          r ∈ LocSet.regions N ∨ r ∈ LocSet.regions U) := by
        rcases hr with ((((h | h) | h) | h) | h) | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · rcases cenv_start_regions C h with h | h
          exacts [Or.inr (Or.inr (Or.inr (Or.inl h))), Or.inl h]
        · rcases aenv_start_regions A h with h | h
          exacts [Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))), Or.inl h]
        · rcases family_regions N h with h | h
          exacts [Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))), Or.inl h]
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      rcases key with rfl | h
      · exact Or.inl (Or.inr (Ctx.regions_fill' F hRw))
      · rcases holdR r h with h | h | h | h
        exacts [Or.inl (Or.inl h), Or.inl (Or.inr (Ctx.regions_fill' F h)), Or.inr h, Or.inl (Or.inr h.2)]
  obtain ⟨D₀⟩ := lem_letloc_rename (HasType.tStart Γ Sg C A N U Ao No Uo L R τ e t hA hτ'
    ⟨hfrΓ, hfrSg, hfrC, hfrA, hfrN, hfrU⟩ hNo' hres D₂) rfl hccD₂ Lf (fun a h => Ctx.atoms_fill' F h) hWF hfresh.1 hfresh.2.2 hgrc
  have D'' : HasType DD FD Θ ⟨Γ, Sg, Function.update C (Loc.root Lf R) (some (.start R τ)),
      A.start DD Θ R Lf, N ∪ rootFamily DD Θ Lf R, U, (Renaming.atom L Lf).aenv Ao,
      (Renaming.atom L Lf).locSet No, (Renaming.atom L Lf).locSet Uo ∪ ∅, AtomRen.expr L Lf e,
      (Renaming.atom L Lf).lty t⟩ :=
    D₀.cast (by
      rw [AtomRen.tenv_self' hfrΓ, AtomRen.locSet_self' hfrSg, AtomRen.cenv_start hfrC hLfC,
        AtomRen.aenv_start_fresh hfrA, AtomRen.locSet_family hfrN, AtomRen.locSet_self' hfrU,
        Set.union_empty]
      rfl)
  have hCroot : C (Loc.root Lf R) = none := by
    cases h' : C (Loc.root Lf R) with
    | none => rfl
    | some le => exact absurd ⟨_, le, h', Or.inl rfl⟩ hLfC
  have hCeq : (Renaming.atom L Lf).cenv C = C := AtomRen.cenv_self' hfrC
  have hAeq : (Renaming.atom L Lf).aenv A = A := AtomRen.aenv_self' hfrA
  refine ⟨D'', ?_, AEnv.WF.start hsort hτ Lf, AEnv.WF.atomRen hAo L Lf, ?_⟩
  swap
  · -- the sorts carried: `M''` of its sort, `C''`, `A''` finite, `N''` finite, `A''` of its sort
    rintro ⟨hΘ, hM, hSgf, hCf, hAf, hNf, hUf, hAw⟩
    have hP : {π | RegPath DD Θ R π}.Finite :=
      (pathOf_finite hwf τ).subset fun π ⟨τ', h1, h2⟩ => by rw [hτ] at h1; cases h1; exact h2
    refine ⟨hΘ, ⟨hM.1.update _ _, fun l c' h => ?_, fun l₁ l₂ h₁ h₂ ha => ?_⟩, hSgf, hCf.update _ _,
      hAf.update _ _, hNf.union (fiber_finite Lf R hP), hUf, hAw.start hτ Lf⟩
    · by_cases hk : l = Loc.root Lf R
      · subst hk
        rw [Function.update_self, Option.some.injEq] at h; subst h
        exact ⟨τ, τ, hτ, .nil _, hc.isCursor⟩
      · rw [Function.update_of_ne hk] at h; exact hM.2.1 l c' h
    · by_cases hk₁ : l₁ = Loc.root Lf R <;> by_cases hk₂ : l₂ = Loc.root Lf R
      · rw [hk₁, hk₂]
      · rw [Function.update_of_ne hk₂] at h₂
        exact absurd ⟨l₂, h₂, by rw [← ha, hk₁]; rfl⟩ hfresh.1
      · rw [Function.update_of_ne hk₁] at h₁
        exact absurd ⟨l₁, h₁, by rw [ha, hk₂]; rfl⟩ hfresh.1
      · rw [Function.update_of_ne hk₁] at h₁; rw [Function.update_of_ne hk₂] at h₂
        exact hM.2.2 l₁ l₂ h₁ h₂ ha
  simp only [ReductPackageAt, BStep.renaming]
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
      have key : a = Lf ∨ (a ∈ Γ.atoms ∨ a ∈ LocSet.atoms Sg ∨ a ∈ C.atoms ∨ a ∈ A.atoms ∨
          a ∈ LocSet.atoms N ∨ a ∈ LocSet.atoms U) := by
        rcases ha with ((((h | h) | h) | h) | h) | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · rcases cenv_start_atoms C h with h | h
          exacts [Or.inr (Or.inr (Or.inr (Or.inl h))), Or.inl h]
        · rcases aenv_start_atoms A h with h | h
          exacts [Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))), Or.inl h]
        · rcases family_atoms N h with h | h
          exacts [Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))), Or.inl h]
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      rcases key with rfl | h
      · exact Or.inl (Or.inl hM''a)
      · have haL : a ≠ L := by
          rintro rfl
          rcases h with h | h | h | h | h | h
          exacts [hfrΓ h, hfrSg h, hfrC h, hfrA h, hfrN h, hfrU h]
        rcases holdA a h with h | h | h | h
        · exact Or.inl (Or.inl (hMa a h))
        · rcases hwA a h with rfl | h
          · exact absurd rfl haL
          · exact Or.inl (Or.inr (Ctx.atoms_fill' F (he''A a h haL)))
        · exact Or.inr h
        · exact Or.inl (Or.inr h.1)
    · simp only [Set.mem_union] at hr
      have key : r = R ∨ (r ∈ Γ.regions ∨ r ∈ LocSet.regions Sg ∨ r ∈ C.regions ∨ r ∈ A.regionsOcc ∨
          r ∈ LocSet.regions N ∨ r ∈ LocSet.regions U) := by
        rcases hr with ((((h | h) | h) | h) | h) | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · rcases cenv_start_regions C h with h | h
          exacts [Or.inr (Or.inr (Or.inr (Or.inl h))), Or.inl h]
        · rcases aenv_start_regions A h with h | h
          exacts [Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))), Or.inl h]
        · rcases family_regions N h with h | h
          exacts [Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))), Or.inl h]
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      rcases key with rfl | h
      · exact Or.inl (Or.inl hM''r)
      · rcases holdR r h with h | h | h | h
        · exact Or.inl (Or.inl (hMr r h))
        · rcases hwR r h with rfl | h
          · exact Or.inl (Or.inl hM''r)
          · exact Or.inl (Or.inr (Ctx.regions_fill' F (by rw [he''R]; exact h)))
        · exact Or.inr h
        · exact Or.inl (Or.inr h.1)
  case singly => exact SinglyBound.letlocRename hsb hfresh.2.1 hfresh.2.2
  case inv =>
    refine ⟨⟨fun ev hev => allocPos_mono (fun l c' h => menv_update_mono hfresh.1 c h) (hinv.1.1 ev hev),
      hinv.1.2⟩, hwf, StoreWF.start hinv.2.2.1 hinv.1 hAR hτ hc hfresh.1 hLfSg hLfC hLfA hLfN hLfU,
      Adequate.letlocStart hinv.2.2.2 hτ (by
          have h := hinv.2.2.2.2.2.1.1 (.letloc (Loc.root L R) (.start R τ) e) (by simp [invScope])
          simp only [Expr.Adeq, LocExprAdeq] at h; exact h.2.1.2)
        (fun h => Expr.adeq_mapPos (f := Loc.mapAtom _) (fun _ => rfl) e h.2.2) (cenv_start_regions C)
        (fun l le h => ?_) (aenv_start_regions A) (family_regions N) (menv_update_regions M c)⟩
    by_cases hk : l = Loc.root Lf R
    · subst hk; rw [Function.update_self, Option.some.injEq] at h; exact Or.inr h.symm
    · rw [Function.update_of_ne hk] at h; exact Or.inl ⟨l, h⟩
  case senv =>
    show AtomRen.locSet L Lf Sg ⊆ Sg
    rw [AtomRen.locSet_self' hfrSg]
  case cenv₁ =>
    intro l le h
    rw [hCeq] at h
    rw [Function.update_of_ne (by rintro rfl; rw [hCroot] at h; cases h)]; exact h
  case newkey =>
    intro l le hl h'
    rw [hCeq] at h'
    by_cases hk : l = Loc.root Lf R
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
    intro R' F π a hR' hF
    have ha : a ∈ AEnv.atoms (AtomRen.aenv L Lf Ao) := ⟨R', F, π, hR', hF⟩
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
    have hNeq : (Renaming.atom L Lf).locSet N = N := AtomRen.locSet_self' hfrN
    have hUeq : (Renaming.atom L Lf).locSet U = U := AtomRen.locSet_self' hfrU
    have hLfloc : AtomLocal (Expr.letloc (Loc.root L R) (.start R τ) e)
        (BStep.letLocStart (DD := DD) (FD := FD) (whole := (Expr.letloc (Loc.root L R) (.start R τ) e))
          Θ S M L R τ e Lf c hτ hc hfresh (hsb.openAtom_eq Lf).symm).freshAtoms Lf := Or.inr (by simp [BStep.freshAtoms])
    rw [hSgeq, hNeq, hUeq, hCeq, hAeq]
    refine ⟨fun l hl => absurd hl (Set.notMem_empty l), fun l h h' => absurd h h', fun l h h' => ?_,
      fun l h h' => absurd h h', fun l le h h' => ?_, fun R' h h' => ?_, fun ρ l₁ l₂ h₁ h₂ hne => ?_,
      fun ρ l₁ l₂ h₁ h₂ hne => ?_, fun R' h h' => by rw [h'] at h; cases h⟩
    · rcases h with h | ⟨ha, hr, -⟩
      · exact absurd h h'
      · exact ⟨ha ▸ hLfloc, Or.inl (hr ▸ hRw)⟩
    · by_cases hk : l = Loc.root Lf R
      · subst hk
        rw [Function.update_self, Option.some.injEq] at h; subst h
        refine ⟨⟨hLfloc, Or.inl hRw⟩, fun l' hl' => by simp [LocExpr.locs] at hl', fun R' hR' => ?_⟩
        simp only [LocExpr.bareRegions, List.mem_singleton] at hR'; subst hR'; exact Or.inl hRw
      · rw [Function.update_of_ne hk, h'] at h; cases h
    · by_cases hr : R' = R
      · subst hr; rw [hAR] at h'; cases h'
      · simp only [AEnv.start, Function.update_of_ne hr, h'] at h; cases h
    · by_cases hr : ρ.region = R
      · obtain ⟨he, -⟩ := aobs_start_eq h₁ hr
        cases he
        exact ⟨Or.inl (hr ▸ hRw), hLfloc⟩
      · exact absurd (Obs.loc.inj (AObs.functional ((aobs_start_ne hr).1 h₁) h₂)) hne
    · exact absurd (Obs.loc.inj (AObs.functional h₁ h₂)) hne

end SoCal

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- lem:preservation-ls, read as def:reduct-package states it (some components
and derivation). -/
theorem lem_preservation_ls_package (b : Boot) {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} {Ao : AEnv} {No Uo : LocSet} {L : Atom} {R : Region} {τ : Ty} {e : Expr} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .letloc (Loc.root L R) (.start R τ) e, t⟩)
    {S : Store} {M : MEnv} {Ntgt Utgt : LocSet}
    (hinv : WfInv DD FD Θ b Γ Sg C A N U M S (.letloc (Loc.root L R) (.start R τ) e))
    (hset : DischargedAgainst N Ntgt Utgt) (hNL : ∀ l ∈ Ntgt, l.atom ≠ L)
    {F : Ctx} (hgr : Grounded FD Γ Sg C A N U M (F.fill (.letloc (Loc.root L R) (.start R τ) e)))
    (hΓ : LocsIn Γ Sg)
    (hsb : SinglyBound (.letloc (Loc.root L R) (.start R τ) e) FD b.L b.R)
    {Droot : Node Θ DD FD} (hrt : Rooted (Θ := Θ) (DD := DD) (FD := FD) M b.L b.R ⟨_, D⟩ Droot)
    (hcc : Droot.2.ClauseComplete) (hsort : AEnv.WF DD Θ Droot.1.A)
    {Lf : Atom} {c : Cursor} (hτ : Θ R = some τ) (hc : IsZeroCursor DD τ c)
    (hfresh : FreshAtomDyn FD M (.letloc (Loc.root L R) (.start R τ) e) Lf)
    (hWF : Lf ∉ (F.fill (.letloc (Loc.root L R) (.start R τ) e)).atoms)
    (hNLf : ∀ l ∈ Ntgt, l.atom ≠ Lf) :
    ReductPackage b Θ _ D Ntgt Utgt S M Θ S (Function.update M (Loc.root Lf R) (some c))
      (AtomRen.expr L Lf e) F .hole (.letloc (Loc.root L R) (.start R τ) e) (AtomRen.expr L Lf e)
      (.letLocStart Θ S M L R τ e Lf c hτ hc hfresh (hsb.openAtom_eq Lf).symm) :=
  let ⟨D'', h⟩ := lem_preservation_ls b D hinv hset hNL hgr hΓ hsb hrt hcc hsort hτ hc hfresh hWF hNLf
  ⟨_, _, _, _, _, _, ∅, D'', h.1⟩

end SoCal
