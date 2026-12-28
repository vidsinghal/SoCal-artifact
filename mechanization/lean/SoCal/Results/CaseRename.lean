/-
lem:preservation-ca, step 2a (typing, the renamings): lem:rename-atom applied
once per pattern binder, each application's hypotheses discharged at the
derivation it is applied to (the one the earlier renamings produced), from
facts about the original clause-body derivation.
-/
import SoCal.Results.CaseSyntax
import SoCal.Results.RenameAtom
import SoCal.Results.FreshOut

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### Atom maps on a term's atoms and binders -/

section MapAtom
variable (g : Atom → Atom)

theorem Expr.atoms_mapAtom (e : Expr) : (e.mapLocs (Loc.mapAtom g) id).atoms = e.atoms.map g := by
  simp only [Expr.atoms, Expr.locs_mapLocs', locAtoms, List.map_map]; rfl

mutual
theorem Expr.binders_mapAtom : ∀ e : Expr,
    (e.mapLocs (Loc.mapAtom g) id).atomBinders.map Prod.fst = (e.atomBinders.map Prod.fst).map g
  | .val v => rfl
  | .app _ ls vs => rfl
  | .datacon _ l vs => rfl
  | .letE x t e₁ e₂ => by
    simp [Expr.mapLocs, Expr.atomBinders, ← Expr.binders_mapAtom e₁, ← Expr.binders_mapAtom e₂]
  | .letloc l le e => by
    simp [Expr.mapLocs, Expr.atomBinders, ← Expr.binders_mapAtom e, Loc.mapAtom]
  | .letregion R τ e => by simp [Expr.mapLocs, Expr.atomBinders, ← Expr.binders_mapAtom e]
  | .case v ps => by simp [Expr.mapLocs, Expr.atomBinders, ← Pat.listBinders_mapAtom ps]
theorem Pat.listBinders_mapAtom : ∀ ps : List Pat,
    (Pat.listAtomBinders (Pat.listMapLocs (Loc.mapAtom g) id ps)).map Prod.fst =
      ((Pat.listAtomBinders ps).map Prod.fst).map g
  | [] => rfl
  | .mk K bs e :: ps => by
    simp [Pat.listMapLocs, Pat.mapLocs, Pat.listAtomBinders, Pat.atomBinders, ← Expr.binders_mapAtom e,
      ← Pat.listBinders_mapAtom ps, LTy.mapLoc, Loc.mapAtom, Function.comp_def]
end

end MapAtom

/-! ### The renaming chain -/

/-- The judgment after the atom renamings `L_h ↦ L_{f,h}`, one after another. -/
noncomputable def judgSeq : List Atom → List Atom → Judg → Judg
  | L :: Ls, Lf :: Lfs, J => judgSeq Ls Lfs (AtomRen.judg L Lf J)
  | _, _, J => J

/-- An atom other than `L_f` is fresh for a renamed object when it is fresh
for the original. -/
theorem notMem_rename_image {X : Set Atom} {L Lf f : Atom} (hf : f ∉ X) (hfLf : f ≠ Lf) :
    f ∉ Atom.rename L Lf '' X := by
  rintro ⟨x, hx, he⟩
  by_cases hxL : x = L
  · simp [Atom.rename, hxL] at he; exact hfLf he.symm
  · simp [Atom.rename, hxL] at he; exact hf (he ▸ hx)

/-- lem:rename-atom along the binder list: every application's hypotheses
(`L_f` fresh for the current term and components, the renamed atom bound
nowhere in the current term, the current derivation clause-complete) hold,
given that the fresh atoms are distinct, none of the renamed atoms, fresh for
the original term and components, and that no renamed atom is bound in the
original term. -/
theorem HasType.renameSeq : ∀ (Ls Lfs : List Atom) (J : Judg) (D : HasType DD FD Θ J),
    D.ClauseComplete → Ls.length = Lfs.length → Lfs.Nodup → (∀ f ∈ Lfs, f ∉ Ls) →
    (∀ f ∈ Lfs, f ∉ J.e.atoms) → (∀ f ∈ Lfs, AtomFreshEnvs f J.Γ J.Sg J.C J.A J.N J.U) →
    (∀ L ∈ Ls, L ∉ J.e.boundAtoms) →
    ∃ D' : HasType DD FD Θ (judgSeq Ls Lfs J), D'.ClauseComplete
  | [], [], J, D, hcc, _, _, _, _, _, _ => ⟨D, hcc⟩
  | L :: Ls, Lf :: Lfs, J, D, hcc, hl, hnd, hdis, hfe, hfenv, hb => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    obtain ⟨hLf, hnd'⟩ := List.nodup_cons.1 hnd
    obtain ⟨Γ, Sg, C, A, N, U, A', N', U', e, t⟩ := J
    obtain ⟨D₁, hcorr, -, -⟩ := lem_rename_atom_corr D hcc L Lf (hfe Lf List.mem_cons_self)
      (hfenv Lf List.mem_cons_self) (hb L List.mem_cons_self)
    have hcc₁ : D₁.ClauseComplete := HasType.cc_of_shape hcorr.shape hcc
    have hCg : AtomRen.CGood Lf C := (hfenv Lf List.mem_cons_self).2.2.1
    refine HasType.renameSeq Ls Lfs _ D₁ hcc₁ hl hnd' ?_ ?_ ?_ ?_
    · exact fun f hf h => hdis f (List.mem_cons_of_mem _ hf) (List.mem_cons_of_mem _ h)
    · intro f hf h
      have hfLf : f ≠ Lf := fun he => hLf (he ▸ hf)
      simp only [AtomRen.judg, AtomRen.expr] at h
      rw [show AtomRen.loc L Lf = Loc.mapAtom (Atom.rename L Lf) from rfl, Expr.atoms_mapAtom] at h
      obtain ⟨x, hx, he⟩ := List.mem_map.1 h
      exact notMem_rename_image (X := {a | a ∈ e.atoms}) (hfe f (List.mem_cons_of_mem _ hf)) hfLf
        ⟨x, hx, he⟩
    · intro f hf
      have hfLf : f ≠ Lf := fun he => hLf (he ▸ hf)
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hfenv f (List.mem_cons_of_mem _ hf)
      simp only [AtomRen.judg]
      refine ⟨?_, ?_, fun h => ?_, ?_, ?_, ?_⟩
      · rw [AtomRen.tenv_atoms]; exact notMem_rename_image h1 hfLf
      · rw [AtomRen.locSet_atoms]; exact notMem_rename_image h2 hfLf
      · exact notMem_rename_image h3 hfLf (AtomRen.cenv_atoms hCg h)
      · rw [AtomRen.aenv_atoms]; exact notMem_rename_image h4 hfLf
      · rw [AtomRen.locSet_atoms]; exact notMem_rename_image h5 hfLf
      · rw [AtomRen.locSet_atoms]; exact notMem_rename_image h6 hfLf
    · intro L' hL' h
      simp only [AtomRen.judg, AtomRen.expr, Expr.boundAtoms] at h
      rw [show AtomRen.loc L Lf = Loc.mapAtom (Atom.rename L Lf) from rfl, Expr.binders_mapAtom] at h
      obtain ⟨b, hbm, he⟩ := List.mem_map.1 h
      by_cases hbL : b = L
      · simp [Atom.rename, hbL] at he
        exact hdis Lf List.mem_cons_self (he ▸ List.mem_cons_of_mem _ hL')
      · simp [Atom.rename, hbL] at he
        exact hb L' (List.mem_cons_of_mem _ hL') (he ▸ hbm)
  | [], _ :: _, _, _, _, hl, _, _, _, _, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _, _, _, _, _ => by simp at hl

/-! ### What the renaming chain does to the judgment -/

namespace AtomRen
variable {L Lf : Atom}

theorem loc_self' {l : Loc} (h : l.atom ≠ L) : AtomRen.loc L Lf l = l := by
  cases l; simp [AtomRen.loc, Loc.mapAtom, Atom.rename, h]

theorem locSet_self' {X : LocSet} (h : L ∉ LocSet.atoms X) : AtomRen.locSet L Lf X = X := by
  ext l
  constructor
  · rintro ⟨l', hl', rfl⟩; rwa [loc_self' fun he => h ⟨l', hl', he⟩]
  · intro hl; exact ⟨l, hl, loc_self' fun he => h ⟨l, hl, he⟩⟩

theorem lty_self' {t : LTy} (h : t.loc.atom ≠ L) : AtomRen.lty L Lf t = t := by
  cases t; simp [AtomRen.lty, LTy.mapLoc, loc_self' h]

theorem aenv_self' {A : AEnv} (h : L ∉ A.atoms) : AtomRen.aenv L Lf A = A := by
  funext R
  cases hR : A R with
  | none => simp [AtomRen.aenv, hR]
  | some s =>
    cases s with
    | unstarted => simp [AtomRen.aenv, hR, AtomRen.astate]
    | started F =>
      simp only [AtomRen.aenv, hR, Option.map_some, AtomRen.astate, Option.some.injEq,
        AState.started.injEq]
      funext π
      cases hF : F π with
      | none => rfl
      | some a =>
        have : a ≠ L := fun he => h ⟨R, F, π, hR, he ▸ hF⟩
        simp [Atom.rename, this]

theorem cenv_self' {C : CEnv} (h : L ∉ C.atoms) : AtomRen.cenv L Lf C = C := by
  refine mapKeys_self (fun k hk => ?_) (fun k le hk => ?_)
  · obtain ⟨le, hle⟩ := Option.isSome_iff_exists.1 hk
    exact loc_self' fun he => h ⟨k, le, hle, Or.inl he⟩
  · have hl : ∀ l ∈ le.locs, l.atom ≠ L := fun l hl he =>
      h ⟨k, le, hk, Or.inr (he ▸ List.mem_map.2 ⟨l, hl, rfl⟩)⟩
    cases le with
    | start R' τ => rfl
    | advTags l K => simp [LocExpr.mapLocs, loc_self' (hl l (by simp [LocExpr.locs]))]
    | after t => simp [LocExpr.mapLocs, LTy.mapLoc_self (loc_self' (hl t.loc (by simp [LocExpr.locs])))]
    | advField l K j t =>
      simp [LocExpr.mapLocs, loc_self' (hl l (by simp [LocExpr.locs])),
        LTy.mapLoc_self (loc_self' (hl t.loc (by simp [LocExpr.locs])))]

end AtomRen

/-- An atom map applied to a variable environment's locations. -/
def TEnv.mapAtom (g : Atom → Atom) (Γ : TEnv) : TEnv := fun x => (Γ x).map (LTy.mapLoc (Loc.mapAtom g))

theorem TEnv.mapAtom_comp (g h : Atom → Atom) (Γ : TEnv) :
    TEnv.mapAtom g (TEnv.mapAtom h Γ) = TEnv.mapAtom (g ∘ h) Γ := by
  funext x; simp only [TEnv.mapAtom]; cases Γ x <;> rfl

theorem setImage_mapAtom_comp (g h : Atom → Atom) (X : LocSet) :
    setImage (Loc.mapAtom g) (setImage (Loc.mapAtom h) X) = setImage (Loc.mapAtom (g ∘ h)) X := by
  simp only [setImage, Set.image_image]; rfl

/-- The renaming chain on a judgment whose `C`, `A`, `N`, `U`, outputs and result
carry none of the renamed atoms: the context and `Σ` are mapped by the
composed renaming, the subject renamed binder by binder, the rest fixed. -/
theorem judgSeq_eq : ∀ (Ls Lfs : List Atom) (J : Judg), Ls.length = Lfs.length →
    (∀ L ∈ Ls, L ∉ J.C.atoms ∧ L ∉ J.A.atoms ∧ L ∉ LocSet.atoms J.N ∧ L ∉ LocSet.atoms J.U ∧
      L ∉ J.A'.atoms ∧ L ∉ LocSet.atoms J.N' ∧ L ∉ LocSet.atoms J.U' ∧ J.t.loc.atom ≠ L) →
    judgSeq Ls Lfs J = ⟨TEnv.mapAtom (Atom.renameSeq Ls Lfs) J.Γ,
      setImage (Loc.mapAtom (Atom.renameSeq Ls Lfs)) J.Sg, J.C, J.A, J.N, J.U, J.A', J.N', J.U',
      J.e.renameAtomsSeq Ls Lfs, J.t⟩
  | [], [], J, _, _ => by
    obtain ⟨Γ, Sg, C, A, N, U, A', N', U', e, t⟩ := J
    simp only [judgSeq, Atom.renameSeq, Expr.renameAtomsSeq]
    congr
    · funext x; simp only [TEnv.mapAtom]; cases Γ x <;> simp [LTy.mapLoc, Loc.mapAtom]
    · ext l; simp [setImage, Loc.mapAtom]
  | L :: Ls, Lf :: Lfs, J, hl, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    obtain ⟨hC, hA, hN, hU, hA', hN', hU', ht⟩ := h L List.mem_cons_self
    simp only [judgSeq]
    rw [judgSeq_eq Ls Lfs _ hl (fun L' hL' => by
      simpa [AtomRen.judg, AtomRen.cenv_self' hC, AtomRen.aenv_self' hA, AtomRen.locSet_self' hN,
        AtomRen.locSet_self' hU, AtomRen.aenv_self' hA', AtomRen.locSet_self' hN',
        AtomRen.locSet_self' hU', AtomRen.lty_self' ht] using h L' (List.mem_cons_of_mem _ hL'))]
    simp only [AtomRen.judg, AtomRen.cenv_self' hC, AtomRen.aenv_self' hA, AtomRen.locSet_self' hN,
      AtomRen.locSet_self' hU, AtomRen.aenv_self' hA', AtomRen.locSet_self' hN',
      AtomRen.locSet_self' hU', AtomRen.lty_self' ht, Atom.renameSeq, Expr.renameAtomsSeq]
    congr 1
    · rw [show AtomRen.tenv L Lf J.Γ = TEnv.mapAtom (Atom.rename L Lf) J.Γ from rfl, TEnv.mapAtom_comp]; rfl
    · rw [show AtomRen.locSet L Lf J.Sg = setImage (Loc.mapAtom (Atom.rename L Lf)) J.Sg from rfl,
        setImage_mapAtom_comp]; rfl
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl

end SoCal
