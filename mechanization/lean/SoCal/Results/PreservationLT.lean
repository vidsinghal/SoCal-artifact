/-
lem:preservation-lt (Preservation: D-LetLoc-Advance-Tags). The shape follows
lem:preservation-ls: typing by lem:letloc-rename at the continuation, the
package items read off the renamed components, store well-formedness by
`StoreWF.tags`, and the two family-wide results (lem:family-frontier,
lem:advance-claim-below) read at `D_root` through `Rooted.node`.
-/
import SoCal.Results.StoreTags
import SoCal.Results.PreservationLS
import SoCal.Skeleton.Stmts
import SoCal.Results.FamilyFrontier
import SoCal.Results.AdvanceClaimBelow

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### The renamed where-block components -/

namespace AtomRen
variable {L Lf : Atom}

theorem cenv_tags {C : CEnv} {ρ : Pos} {L' : Atom} {K : Con} (h : L ∉ C.atoms) (hf : Lf ∉ C.atoms)
    (hL' : L' ≠ L) :
    AtomRen.cenv L Lf (Function.update C ⟨L, ρ⟩ (some (.advTags ⟨L', ρ⟩ K))) =
      Function.update C ⟨Lf, ρ⟩ (some (.advTags ⟨L', ρ⟩ K)) := by
  have hk : ∀ l le, C l = some le → l.atom ≠ L := fun l le hl he => h ⟨l, le, hl, Or.inl he⟩
  have hkf : ∀ l le, C l = some le → l.atom ≠ Lf := fun l le hl he => hf ⟨l, le, hl, Or.inl he⟩
  unfold AtomRen.cenv
  rw [mapKeys_update]
  · rw [show mapKeys (loc L Lf) (LocExpr.mapLocs (loc L Lf) id) C = AtomRen.cenv L Lf C from rfl,
      cenv_self' h]
    congr 1
    · simp [AtomRen.loc, Loc.mapAtom, Atom.rename]
    · simp [LocExpr.mapLocs, loc_self' (show (⟨L', ρ⟩ : Loc).atom ≠ L from hL')]
  · intro a₁ a₂ h₁ h₂ he
    have key : ∀ a, (Function.update C ⟨L, ρ⟩ (some (.advTags ⟨L', ρ⟩ K)) a).isSome →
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

theorem aenv_tags {A : AEnv} {R : Region} {π : Path} {F : Path → Option Atom} (h : L ∉ A.atoms)
    (hF : A R = some (.started F)) :
    AtomRen.aenv L Lf (A.set R (.started (famDescUpdate DD Θ F R π L))) =
      A.set R (.started (famDescUpdate DD Θ F R π Lf)) := by
  funext R'
  by_cases hR : R' = R
  · subst hR
    simp only [AtomRen.aenv, AEnv.set, Function.update_self, Option.map_some, AtomRen.astate,
      Option.some.injEq, AState.started.injEq]
    funext π'
    simp only [famDescUpdate]
    split_ifs
    · simp [Atom.rename]
    · cases hFπ : F π' with
      | none => rfl
      | some a =>
        have : a ≠ L := fun he => h ⟨R', F, π', hF, he ▸ hFπ⟩
        simp [Atom.rename, this]
  · simp only [AtomRen.aenv, AEnv.set, Function.update_of_ne hR]
    exact congrFun (aenv_self' (Lf := Lf) h) R'

end AtomRen

/-! ### Names of the tagged components -/

section Names
variable {a : Atom}

theorem cenv_update_atoms (C : CEnv) (k : Loc) (le : LocExpr) :
    CEnv.atoms (Function.update C k (some le)) ⊆ C.atoms ∪ {k.atom} ∪ {x | x ∈ locAtoms le.locs} := by
  rintro x ⟨l, le', hl, hx⟩
  by_cases hk : l = k
  · subst hk
    rw [Function.update_self, Option.some.injEq] at hl; subst hl
    rcases hx with rfl | hx
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr hx
  · rw [Function.update_of_ne hk] at hl
    exact Or.inl (Or.inl ⟨l, le', hl, hx⟩)

theorem cenv_update_regions (C : CEnv) (k : Loc) (le : LocExpr) :
    CEnv.regions (Function.update C k (some le)) ⊆
      C.regions ∪ {k.pos.region} ∪ {x | x ∈ locRegions le.locs ∨ x ∈ le.bareRegions} := by
  rintro x ⟨l, le', hl, hx⟩
  by_cases hk : l = k
  · subst hk
    rw [Function.update_self, Option.some.injEq] at hl; subst hl
    rcases hx with rfl | hx | hx
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hx)
  · rw [Function.update_of_ne hk] at hl
    exact Or.inl (Or.inl ⟨l, le', hl, hx⟩)

theorem aenv_set_regions {A : AEnv} {R : Region} {st : AState} (hR : (A R).isSome) :
    AEnv.regionsOcc (A.set R st) = A.regionsOcc := by
  ext x
  by_cases hx : x = R
  · subst hx; simp [AEnv.regionsOcc, AEnv.set, hR]
  · simp [AEnv.regionsOcc, AEnv.set, Function.update_of_ne hx]

theorem tagsN_atoms {N Nr : LocSet} {R : Region} {π : Path} :
    LocSet.atoms ((N ∪ {l : Loc | l.atom = a ∧ l.pos.region = R ∧ InDesc DD Θ R π l.pos.path}) \ Nr) ⊆
      LocSet.atoms N ∪ {a} := by
  rintro x ⟨l, ⟨hl | ⟨ha, -⟩, -⟩, rfl⟩
  · exact Or.inl ⟨l, hl, rfl⟩
  · exact Or.inr ha

theorem tagsN_regions {N Nr : LocSet} {R : Region} {π : Path} :
    LocSet.regions ((N ∪ {l : Loc | l.atom = a ∧ l.pos.region = R ∧ InDesc DD Θ R π l.pos.path}) \ Nr) ⊆
      LocSet.regions N ∪ {R} := by
  rintro x ⟨l, ⟨hl | ⟨-, hr, -⟩, -⟩, rfl⟩
  · exact Or.inl ⟨l, hl, rfl⟩
  · exact Or.inr hr

theorem menv_update_atoms' (M : MEnv) (k : Loc) (c : Cursor) :
    MEnv.atoms (Function.update M k (some c)) ⊆ M.atoms ∪ {k.atom} := by
  rintro x ⟨l, hs, rfl⟩
  by_cases hk : l = k
  · subst hk; exact Or.inr rfl
  · rw [Function.update_of_ne hk] at hs; exact Or.inl ⟨l, hs, rfl⟩

theorem menv_update_regions' (M : MEnv) (k : Loc) (c : Cursor) :
    MEnv.regions (Function.update M k (some c)) ⊆ MEnv.regions M ∪ {k.pos.region} := by
  rintro x ⟨l, hs, rfl⟩
  by_cases hk : l = k
  · subst hk; exact Or.inr rfl
  · rw [Function.update_of_ne hk] at hs; exact Or.inl ⟨l, hs, rfl⟩

theorem menv_update_mono' {M : MEnv} {k : Loc} (hM : k.atom ∉ M.atoms) (c : Cursor) {l : Loc} {c' : Cursor}
    (h : M l = some c') : Function.update M k (some c) l = some c' := by
  rw [Function.update_of_ne (by rintro rfl; exact hM ⟨_, by rw [h]; rfl, rfl⟩)]; exact h

end Names

/-! ### Adequacy across a `letloc` contraction -/

/-- Adequacy carried across a `letloc` contraction renaming the bound atom:
the reduct is adequate whenever the redex is; `C''`, `A''`, `N''` and `M''` add
only the redex's region `R`, covered by `Θ` at a declared type; a new `C''`
entry is an old one, or its `start` forms agree with `Θ` and its located types
are coherent.

Subjects are read with their binders and do not count toward coverage, so `R`
occurring in `e` does not cover `R`; the redex's own adequacy (its bound
location `L^{R.π}` adequate) does, at every use site (`hR`). The subject
hypothesis is `hsub : Expr.Adeq DD Θ e → Expr.Adeq DD Θ e''`. -/
theorem Adequate.letloc {b : Boot} {Γ : TEnv} {Sg : LocSet} {C C'' : CEnv} {A A'' : AEnv}
    {N N'' U : LocSet} {M M'' : MEnv} {S : Store} {e e'' : Expr} {R : Region}
    (h : Adequate DD FD Θ (invScope b Γ Sg C A N U M S e))
    (hR : ∃ τ, Θ R = some τ ∧ Declared DD τ) (hsub : Expr.Adeq DD Θ e → Expr.Adeq DD Θ e'')
    (hCr : CEnv.regions C'' ⊆ CEnv.regions C ∪ {R})
    (hCv : ∀ l le, C'' l = some le → (∃ l', C l' = some le) ∨
      ((∀ R' τ', le = .start R' τ' → Θ R' = some τ') ∧ ∀ t ∈ le.ltys, t.Coherent DD Θ))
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
    · obtain ⟨τ, hτ, -⟩ := hR; rw [hτ]; rfl
  · simp only [invScope, List.mem_singleton] at hx; subst hx
    exact hsub (h3s e (by simp [invScope]))
  · simp only [invScope, List.mem_singleton, exists_eq_left] at hRτ h4
    obtain ⟨l, hl'⟩ := hRτ
    rcases hCv l _ hl' with ⟨l', hl''⟩ | ⟨hst, -⟩
    · exact h4 Rτ ⟨l', hl''⟩
    · exact hst Rτ.1 Rτ.2 rfl
  · simp only [invScope, List.mem_singleton, exists_eq_left] at ht' h7
    rcases ht' with h | ⟨l, le, hle, htl⟩ | h
    · exact h7 t (Or.inl h)
    · rcases hCv l le hle with ⟨l', hl'⟩ | ⟨-, hco⟩
      · exact h7 t (Or.inr (Or.inl ⟨l', le, hl', htl⟩))
      · exact hco t htl
    · exact h7 t (Or.inr (Or.inr h))
  · rcases hreg x hx with hx | rfl
    · exact h8 x hx
    · exact hR

/-- The invariant's subject is adequate. -/
theorem WfInv.subjAdeq {b : Boot} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {M : MEnv} {S : Store} {e : Expr} (hinv : WfInv DD FD Θ b Γ Sg C A N U M S e) : Expr.Adeq DD Θ e :=
  hinv.2.2.2.2.2.1.1 e (by simp [invScope])

/-- A `letloc`'s bound location is adequate at an adequate `letloc`. -/
theorem Expr.adeq_letloc_loc {l : Loc} {le : LocExpr} {e : Expr} (h : Expr.Adeq DD Θ (.letloc l le e)) :
    ∃ τ, Θ l.pos.region = some τ ∧ Declared DD τ := h.1

/-! ### The renamed pending-location set -/

theorem AtomRen.locSet_tagsN {N : LocSet} {L Lf L₀ : Atom} {ρ : Pos} {K : Con} {τp : Ty}
    (h : L ∉ LocSet.atoms N) (hL₀ : L₀ ≠ L) (hL₀f : L₀ ≠ Lf) :
    AtomRen.locSet L Lf ((N ∪ {l : Loc | l.atom = L ∧ l.pos.region = ρ.region ∧
        InDesc DD Θ ρ.region ρ.path l.pos.path}) \ tagsNr DD L₀ ρ K τp) =
      (N ∪ {l : Loc | l.atom = Lf ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path}) \
        tagsNr DD L₀ ρ K τp := by
  ext l
  constructor
  · rintro ⟨l₀, ⟨hl₀ | ⟨ha, hr, hd⟩, hnr⟩, rfl⟩
    · have hne : l₀.atom ≠ L := fun he => h ⟨l₀, hl₀, he⟩
      rw [AtomRen.loc_self' hne]; exact ⟨Or.inl hl₀, hnr⟩
    · obtain ⟨la, lq⟩ := l₀
      simp only at ha; subst ha
      refine ⟨Or.inr ⟨by simp [AtomRen.loc, Loc.mapAtom, Atom.rename], hr, hd⟩, fun hn => hL₀f ?_⟩
      have := hn.1; simp [AtomRen.loc, Loc.mapAtom, Atom.rename] at this; exact this.symm
  · rintro ⟨hl | ⟨ha, hr, hd⟩, hnr⟩
    · by_cases hne : l.atom = L
      · exact absurd ⟨l, hl, hne⟩ h
      · exact ⟨l, ⟨Or.inl hl, hnr⟩, AtomRen.loc_self' hne⟩
    · refine ⟨⟨L, l.pos⟩, ⟨Or.inr ⟨rfl, hr, hd⟩, fun hn => hL₀ hn.1.symm⟩, ?_⟩
      obtain ⟨la, lq⟩ := l
      simp only at ha; subst ha
      simp [AtomRen.loc, Loc.mapAtom, Atom.rename]

/-! ### lem:preservation-lt -/

/-- The set `N_r` a T-LetLoc-Advance-Tags instance's where-block names: the
pending locations on the chain root `L₀` below `ρ` under another constructor
than `K` (`tagsNr`); empty at every other rule. -/
def DNode.advTagsNr : DNode DD FD → LocSet
  | .e _ _ (.tAdvTags (L₀ := L₀) (ρ := ρ) (K := K) (τp := τp) ..) => tagsNr DD L₀ ρ K τp
  | _ => ∅

/-- lem:preservation-lt with the reduct's components the document names:
`ρ` the atom renaming `L ↦ L_f`,
`N'' = (N ∪ {L_f^{R.π.π_c} | π_c ∈ paths(typeAt(τ_R, π))}) − N_r` with `N_r` the
rule instance's where-block set (`DNode.advTagsNr`), `Σ'' = Σ`, `U'' = U`,
`C'' = C ∪ {L_f^{R.π} ↦ advanceTags L'^{R.π} for K}` and
`A'' = A[R ↦ A(R)[desc(R.π) := L_f]]` (`LTStmt`
leaves them existential). -/
theorem lem_preservation_lt_package (b : Boot) :
  ∀ {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {Ao : AEnv} {No Uo : LocSet}
    {L L' : Atom} {ρ : Pos} {K : Con} {e : Expr} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .letloc ⟨L, ρ⟩ (.advTags ⟨L', ρ⟩ K) e, t⟩)
    {S : Store} {M : MEnv} {Ntgt Utgt : LocSet} {F : Ctx}, ConfigHyps DD FD Θ b D S M Ntgt Utgt F →
    (∀ l ∈ Ntgt, l.atom ≠ L) →
    ∀ {Lf : Atom} {c : Cursor} (hc : MRes DD Θ M ⟨L', ρ⟩ c)
      (hfresh : FreshAtomDyn FD M (.letloc ⟨L, ρ⟩ (.advTags ⟨L', ρ⟩ K) e) Lf)
      {e' : Expr} (hred : e' = e.openAtom L Lf),
    (∀ l ∈ Ntgt, l.atom ≠ Lf) →
    WholeFresh (DD := DD) (FD := FD) (whole := Ctx.hole.fill (.letloc ⟨L, ρ⟩ (.advTags ⟨L', ρ⟩ K) e)) F (.letLocTags Θ S M L L' ρ K e Lf c hc hfresh hred) →
    (BStep.letLocTags (DD := DD) (FD := FD) (whole := Ctx.hole.fill (.letloc ⟨L, ρ⟩ (.advTags ⟨L', ρ⟩ K) e))
        Θ S M L L' ρ K e Lf c hc hfresh hred).renaming = .atom L Lf ∧
    PackageWith DD FD Θ b D Ntgt Utgt S M F .hole
      (.letLocTags Θ S M L L' ρ K e Lf c hc hfresh hred)
      (fun Sg'' C'' A'' N'' U'' _ _ => Sg'' = Sg ∧ U'' = U ∧
        C'' = Function.update C ⟨Lf, ρ⟩ (some (.advTags ⟨L', ρ⟩ K)) ∧
        N'' = (N ∪ {l | l.atom = Lf ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path}) \
          (DNode.e _ _ D).advTagsNr ∧
        ∀ Fm, A ρ.region = some (.started Fm) →
          A'' = A.set ρ.region (.started (famDescUpdate DD Θ Fm ρ.region ρ.path Lf))) := by
  intro Γ Sg C A N U Ao No Uo L L' ρ K e t D S M Ntgt Utgt Fx hyp hNL Lf c hc hfresh e' hred hNLf hWFB
  refine ⟨rfl, ?_⟩
  obtain ⟨hinv, hset, hgr, _hΓ, hsb, ⟨Droot, hrt, hcc, hsortR⟩, hM⟩ := hyp
  obtain rfl : e' = AtomRen.expr L Lf e := hred.trans (hsb.openAtom_eq Lf)
  have hWF : Lf ∉ (Fx.fill (Expr.letloc ⟨L, ρ⟩ (.advTags ⟨L', ρ⟩ K) e)).atoms := hWFB.1 Lf (by simp [BStep.freshAtoms])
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
  obtain ⟨pJ, Jn, hJ, -, -, hJin, -, -, hNR, hUR, -, hobsR, hswfR, houtR, hsbR, J₀, D₀, hJn, he₀, -, -⟩ :=
    Rooted.node hrt hinv.2.2.1
  -- the redex's names
  have hLw : L ∈ (Expr.letloc ⟨L, ρ⟩ (.advTags ⟨L', ρ⟩ K) e).atoms := by
    simp [Expr.atoms, Expr.locs, locAtoms]
  have hRw : ρ.region ∈ (Expr.letloc ⟨L, ρ⟩ (.advTags ⟨L', ρ⟩ K) e).regions := by
    simp [Expr.regions, Expr.locs, locRegions]
  have hL'w : L' ∈ (Expr.letloc ⟨L, ρ⟩ (.advTags ⟨L', ρ⟩ K) e).atoms := by
    simp [Expr.atoms, Expr.locs, LocExpr.locs, locAtoms]
  have hwA : ∀ a ∈ (Expr.letloc ⟨L, ρ⟩ (.advTags ⟨L', ρ⟩ K) e).atoms, a = L ∨ a = L' ∨ a ∈ e.atoms := by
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
  have hwR : ∀ r ∈ (Expr.letloc ⟨L, ρ⟩ (.advTags ⟨L', ρ⟩ K) e).regions, r = ρ.region ∨ r ∈ e.regions := by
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
  have heR : ∀ r ∈ e.regions, r ∈ (Expr.letloc ⟨L, ρ⟩ (.advTags ⟨L', ρ⟩ K) e).regions := fun r hr => by
    simp only [Expr.regions, Expr.locs, LocExpr.locs, Expr.bareRegions, LocExpr.bareRegions, locRegions,
      List.map_cons, List.map_append, List.mem_cons, List.mem_append, List.nil_append] at hr ⊢
    rcases hr with hr | hr <;> simp [hr]
  have heE : AtomRen.expr L Lf e = e.mapLocs (Loc.mapAtom (Atom.rename L Lf)) id := rfl
  have he''R : (AtomRen.expr L Lf e).regions = e.regions := by rw [heE, Expr.regions_mapAtom]
  have he''A : ∀ a ∈ e.atoms, a ≠ L → a ∈ (AtomRen.expr L Lf e).atoms := fun a ha hne => by
    rw [heE, Expr.atoms_mapAtom]; exact List.mem_map.2 ⟨a, ha, AtomRen.rename_ne hne⟩
  have hMa : ∀ a ∈ M.atoms, a ∈ MEnv.atoms (Function.update M ⟨Lf, ρ⟩ (some c.tagNext)) := by
    rintro a ⟨l, hs, rfl⟩
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨l, by rw [menv_update_mono' (k := ⟨Lf, ρ⟩) hfresh.1 _ hc']; rfl, rfl⟩
  have hMr : ∀ r ∈ MEnv.regions M, r ∈ MEnv.regions (Function.update M ⟨Lf, ρ⟩ (some c.tagNext)) := by
    rintro r ⟨l, hs, rfl⟩
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨l, by rw [menv_update_mono' (k := ⟨Lf, ρ⟩) hfresh.1 _ hc']; rfl, rfl⟩
  have hM''a : Lf ∈ MEnv.atoms (Function.update M ⟨Lf, ρ⟩ (some c.tagNext)) := ⟨⟨Lf, ρ⟩, by simp, rfl⟩
  have hL'M : L' ∈ M.atoms ∧ ρ.region ∈ MEnv.regions M := MDef.names ⟨c, hc⟩
  have holdA : ∀ a, (a ∈ Γ.atoms ∨ a ∈ LocSet.atoms Sg ∨ a ∈ C.atoms ∨ a ∈ A.atoms ∨
      a ∈ LocSet.atoms N ∨ a ∈ LocSet.atoms U) →
      a ∈ M.atoms ∨ a ∈ (Expr.letloc ⟨L, ρ⟩ (.advTags ⟨L', ρ⟩ K) e).atoms ∨ a ∈ funsAtoms FD ∨
        a ∈ (Fx.fill (AtomRen.expr L Lf e)).atoms ∧ a ∈ (Fx.fill (Expr.letloc ⟨L, ρ⟩ (.advTags ⟨L', ρ⟩ K) e)).atoms := by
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
      r ∈ MEnv.regions M ∨ r ∈ (Expr.letloc ⟨L, ρ⟩ (.advTags ⟨L', ρ⟩ K) e).regions ∨
        r ∈ funsRegions FD ∨
        r ∈ (Fx.fill (AtomRen.expr L Lf e)).regions ∧ r ∈ (Fx.fill (Expr.letloc ⟨L, ρ⟩ (.advTags ⟨L', ρ⟩ K) e)).regions := by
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
  | tAdvTags _ _ _ _ _ _ _ _ _ _ _ L₀ _ _ τR τp τs F _ _ hA hN hR hτp hK hself hroot hchain hothers
      hfr hNo' hres hF D₂ =>
  have hccD₂ : D₂.ClauseComplete := hccD
  obtain ⟨hfrΓ, hfrSg, hfrC, hfrA, hfrN, hfrU⟩ := hfr
  have hL'L : L' ≠ L := fun he => hfrA (he ▸ AObs.loc_atom hA)
  have hL'f : L' ≠ Lf := fun he => hLfA (he ▸ AObs.loc_atom hA)
  have hL₀ : L₀ ≠ L ∧ L₀ ≠ Lf := by
    rcases chainRoot_atom hroot with h' | h'
    · simp only at h'; rw [h']; exact ⟨hL'L, hL'f⟩
    · exact ⟨fun he => hfrC (he ▸ h'), fun he => hLfC (he ▸ h')⟩
  -- item rp:typing: lem:letloc-rename at the continuation
  have hgrc : Grounded FD Γ Sg (Function.update C ⟨L, ρ⟩ (some (.advTags ⟨L', ρ⟩ K)))
      (A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L)))
      ((N ∪ {l | l.atom = L ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path}) \
        tagsNr DD L₀ ρ K τp) U M (Fx.fill (.letloc ⟨L, ρ⟩ (.advTags ⟨L', ρ⟩ K) e)) := by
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
        · rcases tagsN_atoms h with h | h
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
        · rcases tagsN_regions h with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      rcases key with rfl | h
      · exact Or.inl (Or.inr (Ctx.regions_fill' Fx hRw))
      · rcases holdR r h with h | h | h | h
        exacts [Or.inl (Or.inl h), Or.inl (Or.inr (Ctx.regions_fill' Fx h)), Or.inr h, Or.inl (Or.inr h.2)]
  obtain ⟨D₀'⟩ := lem_letloc_rename (HasType.tAdvTags Γ Sg C A N U Ao No Uo L L' L₀ ρ K τR τp τs F e t hA hN hR
    hτp hK hself hroot hchain hothers ⟨hfrΓ, hfrSg, hfrC, hfrA, hfrN, hfrU⟩ hNo' hres hF D₂) rfl hccD₂ Lf
    (fun a h => Ctx.atoms_fill' Fx h) hWF hfresh.1 hfresh.2.2 hgrc
  have hNeq := AtomRen.locSet_tagsN (DD := DD) (Θ := Θ) (N := N) (Lf := Lf) (ρ := ρ) (K := K) (τp := τp)
    hfrN hL₀.1 hL₀.2
  unfold tagsNr at hNeq
  have D'' : HasType DD FD Θ ⟨Γ, Sg, Function.update C ⟨Lf, ρ⟩ (some (.advTags ⟨L', ρ⟩ K)),
      A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path Lf)),
      (N ∪ {l | l.atom = Lf ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path}) \
        tagsNr DD L₀ ρ K τp, U, (Renaming.atom L Lf).aenv Ao,
      (Renaming.atom L Lf).locSet No, (Renaming.atom L Lf).locSet Uo ∪ ∅, AtomRen.expr L Lf e,
      (Renaming.atom L Lf).lty t⟩ :=
    D₀'.cast (by
      dsimp only
      rw [AtomRen.tenv_self' hfrΓ, AtomRen.locSet_self' hfrSg, AtomRen.cenv_tags hfrC hLfC hL'L,
        AtomRen.aenv_tags hfrA hF, hNeq, AtomRen.locSet_self' hfrU, Set.union_empty]
      rfl)
  -- the two family-wide results, read at `D_root`
  have hsubj : Jn.subject = .inl (.letloc ⟨L, ρ⟩ (.advTags ⟨L', ρ⟩ K) e) := by
    rw [hJn]; simp only [DNode.subject]; rw [he₀]
  have hAroot : ∃ l, AObs DD Θ Droot.1.A ⟨ρ.region, []⟩ (.loc l) := by
    obtain ⟨τF, hθF, hFdom⟩ := hsort _ F hF
    obtain ⟨L₁, hL₁⟩ := Option.isSome_iff_exists.1 ((hFdom []).2 (.nil τF))
    exact ⟨⟨L₁, ⟨ρ.region, []⟩⟩, (hobsR _ _).1 ⟨⟨τF, hθF, .nil τF⟩, Or.inr ⟨F, L₁, hF, hL₁, rfl⟩⟩⟩
  have hτJ : PosTy DD Θ ρ τp := ⟨τR, hR, hτp⟩
  have hfront : front DD Θ S M Droot.1.N ⟨L', ρ⟩ = c := by
    rw [← hNR]; exact front_of_mem hN hc (fun c' h' => MRes.functional hM h' hc)
  have hpos : ρ ∈ AEnv.positions DD Θ A := by
    obtain ⟨hrp, ⟨hA', -⟩ | ⟨F', L₁, hF', -, -⟩⟩ := hA
    · rw [hF] at hA'; cases hA'
    · exact ⟨by rw [hF']; rfl, hrp⟩
  have hi : (c.idx : ℤ) > S.maxIdx ρ := (hinv.2.2.1.allocation.2 ρ hpos _ hA).2.2 hN c hc
  have hff : ∀ πc, PathOf DD τp πc → πc ≠ [] → (c.ix πc : ℤ) > S.maxIdx (ρ.extend πc) := by
    intro πc hπ hne
    have := lem_family_frontier hwf Droot.2 hcc hinv.1 hswfR hM hsortR hsbR houtR hJ hJin hsubj
      (Or.inl ⟨K, rfl⟩) hAroot hτJ (by rw [hfront]; simpa [Cursor.ix, Cursor.rootAt, Cursor.proj_nil] using hi)
      πc hπ hne
    rwa [hfront] at this
  have hacb : ∀ Lu π'', PathOf DD τp π'' → π'' ≠ [] → (⟨Lu, ρ.extend π''⟩ : Loc) ∈ U →
      ∀ τκ, TypeAt DD τp π'' τκ → ∀ πe, PathOf DD τκ πe →
        (endOf DD Θ S M ⟨Lu, ρ.extend π''⟩).ix πe ≤ c.ix (π'' ++ πe) := by
    intro Lu π'' hπ hne hU τκ hT πe hπe
    have := (lem_advance_claim_below hwf Droot.2 hcc hinv.1 hswfR hM hsortR hsbR houtR hJ hJin hsubj
      (Or.inl ⟨K, rfl⟩) hAroot hτJ hπ hne (by rw [← hUR]; exact hU)).2.2 τκ hT πe hπe
    rwa [hfront] at this
  -- store well-formedness at the reduct
  have hswf'' := StoreWF.tags hinv.2.2.1 hM hA hN hR hτp hothers hF hc hfresh.1 hLfSg hLfC hLfA hLfN hLfU
    hL₀.2 hff hacb
  rw [← tagsFam_eq hR hτp] at hswf''
  have hAP : AllocPos DD Θ (Function.update M ⟨Lf, ρ⟩ (some c.tagNext)) = AllocPos DD Θ M :=
    ((lem_allocpos_step hM (BStep.letLocTags (DD := DD) (FD := FD)
      (whole := .letloc ⟨L, ρ⟩ (.advTags ⟨L', ρ⟩ K) e) Θ S M L L' ρ K e Lf c hc hfresh hred)).2
      (Or.inl ⟨_, _, _, rfl, fun R τ h' => by cases h'⟩)).2
  have hCeq : (Renaming.atom L Lf).cenv C = C := AtomRen.cenv_self' hfrC
  have hAeq : (Renaming.atom L Lf).aenv A = A := AtomRen.aenv_self' hfrA
  have hCρ : C ⟨Lf, ρ⟩ = none := by
    cases h' : C ⟨Lf, ρ⟩ with
    | none => rfl
    | some le => exact absurd ⟨_, le, h', Or.inl rfl⟩ hLfC
  have hLfloc : AtomLocal (Expr.letloc ⟨L, ρ⟩ (.advTags ⟨L', ρ⟩ K) e)
      (BStep.letLocTags (DD := DD) (FD := FD) (whole := .letloc ⟨L, ρ⟩ (.advTags ⟨L', ρ⟩ K) e)
        Θ S M L L' ρ K e Lf c hc hfresh hred).freshAtoms Lf := Or.inr (by simp [BStep.freshAtoms])
  refine ⟨Sg, Function.update C ⟨Lf, ρ⟩ (some (.advTags ⟨L', ρ⟩ K)),
    A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path Lf)),
    (N ∪ {l | l.atom = Lf ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path}) \
      tagsNr DD L₀ ρ K τp, U, (Renaming.atom L Lf).aenv Ao, D'',
    ⟨rfl, rfl, rfl, rfl, fun Fm hFm => by rw [hF] at hFm; cases hFm; rfl⟩, ?_, hsort.descUpdate hF _ _,
    AEnv.WF.atomRen hAo L Lf, ?_⟩
  swap
  · -- the sorts carried
    rintro ⟨hΘ, hMw, hSgf, hCf, hAf, hNf, hUf, hAw⟩
    have hP : {π | InDesc DD Θ ρ.region ρ.path π}.Finite := by
      refine ((pathOf_finite hwf τp).image fun πc => ρ.path ++ πc).subset ?_
      intro π hπ
      obtain ⟨πc, hπc, rfl⟩ := (inDesc_out_iff (lout := (⟨Lf, ρ⟩ : Loc)) hR hτp).1 hπ
      exact ⟨πc, hπc, rfl⟩
    refine ⟨hΘ, ⟨hMw.1.update _ _, fun l c' h' => ?_, fun l₁ l₂ h₁ h₂ ha => ?_⟩, hSgf, hCf.update _ _,
      hAf.update _ _, (hNf.union (fiber_finite Lf ρ.region hP)).subset Set.diff_subset, hUf,
      hAw.descUpdate hF _ _⟩
    · by_cases hk : l = ⟨Lf, ρ⟩
      · subst hk
        rw [Function.update_self, Option.some.injEq] at h'; subst h'
        exact ⟨τR, τp, hR, hτp, (MRes.isCursor hM hc hR hτp).tagNext⟩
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
      rintro l ⟨⟨hl | ⟨ha, -, -⟩, -⟩, hlt⟩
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
        · rcases tagsN_atoms h with h | h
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
        · rcases tagsN_regions h with h | h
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
        (by rw [aenv_set_regions (by rw [hF]; rfl)]; exact fun x hx => Or.inl hx) tagsN_regions
        (menv_update_regions' M _ _)⟩
    · intro x hx
      rcases cenv_update_regions C _ _ hx with (h | h) | h
      · exact Or.inl h
      · exact Or.inr h
      · simp [LocExpr.locs, locRegions, LocExpr.bareRegions] at h; exact Or.inr h
    · intro l le h
      by_cases hk : l = ⟨Lf, ρ⟩
      · subst hk; rw [Function.update_self, Option.some.injEq] at h; subst h
        exact Or.inr ⟨(fun R τ h' => by cases h'), (fun t ht => by simp [LocExpr.ltys] at ht)⟩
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
    simp only [Set.mem_diff, Set.mem_union, Set.mem_setOf_eq, tagsNr]
    rw [inDesc_out_iff (lout := (⟨Lf, ρ⟩ : Loc)) hR hτp]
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
    · rcases h with ⟨h | ⟨ha, hr, -⟩, -⟩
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

/-- lem:preservation-lt as the skeleton states it (`LTStmt`): the package, its
components left existential. -/
theorem lem_preservation_lt (b : Boot) : LTStmt DD FD Θ b := by
  intro Γ Sg C A N U Ao No Uo L L' ρ K e t D S M Ntgt Utgt Fx hyp hNL Lf c hc hfresh e' hred hNLf hWFB
  exact PackageWithV.toAtV DD FD Θ (lem_preservation_lt_package b D hyp hNL hc hfresh hred hNLf hWFB).2

end SoCal
