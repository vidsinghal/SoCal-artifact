/-
lem:preservation-ca, step 1 (syntax): D-Case's reduct, a simultaneous atom
renaming of the pattern's binders followed by a simultaneous substitution of
their variables, is the per-binder composition the proof applies — the atom
renamings one binder at a time (lem:rename-atom), then the substitutions one
variable at a time (lem:subst-val). The substitution half reuses the plain
substitution identity of Results/SubstPlain (`Expr.substAll_eq`).
-/
import SoCal.Results.SubstPlain
import SoCal.Results.PreservationLR

namespace SoCal

/-! Local copy of `Expr.mapLocs_comp` (Results/CallSubst), kept here so the D-Case
chain does not depend on the D-App development. -/
mutual
private theorem Expr.mapLocs_comp_c (f₁ f₂ : Loc → Loc) :
    ∀ e : Expr, (e.mapLocs f₁ id).mapLocs f₂ id = e.mapLocs (f₂ ∘ f₁) id
  | .val v => by cases v <;> rfl
  | .app _ ls vs => by
    simp only [Expr.mapLocs, List.map_map]
    congr 1; exact List.map_congr_left fun v _ => by cases v <;> rfl
  | .datacon _ l vs => by
    simp only [Expr.mapLocs, List.map_map]
    congr 1; exact List.map_congr_left fun v _ => by cases v <;> rfl
  | .letE x t e₁ e₂ => by
    simp only [Expr.mapLocs, Expr.mapLocs_comp_c f₁ f₂ e₁, Expr.mapLocs_comp_c f₁ f₂ e₂]; rfl
  | .letloc l le e => by
    simp only [Expr.mapLocs, Expr.mapLocs_comp_c f₁ f₂ e]
    congr 1; cases le <;> rfl
  | .letregion R τ e => by simp only [Expr.mapLocs, Expr.mapLocs_comp_c f₁ f₂ e]; rfl
  | .case v ps => by
    simp only [Expr.mapLocs, Pat.listMapLocs_comp_c f₁ f₂ ps]
    congr 1; cases v <;> rfl
private theorem Pat.listMapLocs_comp_c (f₁ f₂ : Loc → Loc) :
    ∀ ps : List Pat, Pat.listMapLocs f₂ id (Pat.listMapLocs f₁ id ps) = Pat.listMapLocs (f₂ ∘ f₁) id ps
  | [] => rfl
  | .mk K bs e :: ps => by
    simp only [Pat.listMapLocs, Pat.mapLocs, Expr.mapLocs_comp_c f₁ f₂ e, Pat.listMapLocs_comp_c f₁ f₂ ps,
      List.map_map]
    rfl
end

/-- The atom renamings `L_h ↦ L_{f,h}` applied one after another. -/
def Atom.renameSeq : List Atom → List Atom → Atom → Atom
  | L :: Ls, Lf :: Lfs, a => Atom.renameSeq Ls Lfs (Atom.rename L Lf a)
  | _, _, a => a

/-- lem:rename-atom applied once per binder, in order. -/
def Expr.renameAtomsSeq : Expr → List Atom → List Atom → Expr
  | e, L :: Ls, Lf :: Lfs => (AtomRen.expr L Lf e).renameAtomsSeq Ls Lfs
  | e, _, _ => e

theorem Atom.renameSeq_fix : ∀ (Ls Lfs : List Atom) (b : Atom), b ∉ Ls → Atom.renameSeq Ls Lfs b = b
  | L :: Ls, Lf :: Lfs, b, hb => by
    have hbL : b ≠ L := fun h => hb (h ▸ List.mem_cons_self)
    simp only [Atom.renameSeq, Atom.rename, hbL, if_false]
    exact Atom.renameSeq_fix Ls Lfs b (fun h => hb (List.mem_cons_of_mem _ h))
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl

/-- The sequential renaming is the simultaneous one (first match), when no
fresh atom is one of the binders' atoms. -/
theorem Atom.renameSeq_eq : ∀ (Ls Lfs : List Atom), Ls.length = Lfs.length → (∀ f ∈ Lfs, f ∉ Ls) →
    ∀ a, Atom.renameSeq Ls Lfs a = Atom.renameVec (Ls.zip Lfs) a
  | [], [], _, _, a => by simp [Atom.renameSeq, Atom.renameVec]
  | L :: Ls, Lf :: Lfs, hl, hfr, a => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have hfr' : ∀ f ∈ Lfs, f ∉ Ls := fun f hf h =>
      hfr f (List.mem_cons_of_mem _ hf) (List.mem_cons_of_mem _ h)
    by_cases ha : a = L
    · subst ha
      simp only [Atom.renameSeq, Atom.rename, if_true, Atom.renameVec, List.zip_cons_cons,
        List.find?_cons, decide_true]
      exact Atom.renameSeq_fix Ls Lfs Lf (fun h => hfr Lf List.mem_cons_self (List.mem_cons_of_mem _ h))
    · have hLa : ¬ (L = a) := fun h => ha h.symm
      simp only [Atom.renameSeq, Atom.rename, ha, if_false, Atom.renameVec, List.zip_cons_cons,
        List.find?_cons, hLa, decide_false]
      exact Atom.renameSeq_eq Ls Lfs hl hfr' a
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl

theorem Expr.renameAtomsSeq_eq : ∀ (e : Expr) (Ls Lfs : List Atom),
    e.renameAtomsSeq Ls Lfs = e.mapLocs (Loc.mapAtom (Atom.renameSeq Ls Lfs)) id
  | e, L :: Ls, Lf :: Lfs => by
    simp only [Expr.renameAtomsSeq]
    rw [Expr.renameAtomsSeq_eq _ Ls Lfs, AtomRen.expr, Expr.mapLocs_comp_c]
    rfl
  | e, [], _ => by
    simp only [Expr.renameAtomsSeq]
    rw [show Loc.mapAtom (Atom.renameSeq [] _) = id from funext fun l => rfl]
    exact (Expr.mapLocs_self e (fun _ _ => rfl) (fun _ _ => rfl)).symm
  | e, _ :: _, [] => by
    simp only [Expr.renameAtomsSeq]
    rw [show Loc.mapAtom (Atom.renameSeq (_ :: _) []) = id from funext fun l => rfl]
    exact (Expr.mapLocs_self e (fun _ _ => rfl) (fun _ _ => rfl)).symm

/-- D-Case's reduct is the per-binder composition: the atom renamings one
binder at a time, then the substitutions one variable at a time. The side
conditions are the ones D-Case and T-Pattern supply: the fresh atoms are none
of the binders' atoms, the variables are distinct, and the substituted values
(location values) carry no variable, so no capture can arise. -/
theorem case_reduct_eq (eκ : Expr) (Ls Lfs : List Atom) (xs : List Var) (vals : List Val)
    (hl : Ls.length = Lfs.length) (hfr : ∀ f ∈ Lfs, f ∉ Ls) (hxl : xs.length = vals.length)
    (hnd : xs.Nodup) (hv : ∀ v ∈ vals, v.vars = []) :
    (eκ.mapLocs (Loc.mapAtom (Atom.renameVec (Ls.zip Lfs))) id).substVec xs vals =
      (eκ.renameAtomsSeq Ls Lfs).substAll xs vals := by
  have hren : eκ.mapLocs (Loc.mapAtom (Atom.renameVec (Ls.zip Lfs))) id = eκ.renameAtomsSeq Ls Lfs := by
    rw [Expr.renameAtomsSeq_eq]
    congr 1
    funext l
    simp [Loc.mapAtom, Atom.renameSeq_eq Ls Lfs hl hfr]
  rw [hren, Expr.substAll_eq _ xs vals hxl hnd (fun v hv' w hw => by simp [hv v hv'] at hw)
    (fun v hv' z _ hz => by simp [hv v hv'] at hz)]
  refine Expr.substV_eq_substP _ _ fun y u hu w hw => ?_
  simp only [vecSubst, Option.map_eq_some_iff] at hu
  obtain ⟨p, hp, rfl⟩ := hu
  have := hv p.2 (List.of_mem_zip (List.mem_of_find?_eq_some hp)).2
  simp [this] at hw

end SoCal
