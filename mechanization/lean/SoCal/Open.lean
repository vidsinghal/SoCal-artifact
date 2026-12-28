/-
Binder opening: the lexical replacement of a name the dynamic rules apply to
the scope of the binder they consume. `e{L_f/L}` replaces the free occurrences
of the atom `L` in `e`; `e{R_f/R}` the free occurrences of the region `R`; the
simultaneous form `e{L⃗_f/L⃗'}` a vector of atoms at once. A binder of the
replaced name inside `e` keeps its name and nothing in its scope is changed.

Scope: a `letloc L^ρ = le in e` binds `L` in `e` (not in `ρ`, not in `le`); a
`letregion R : τ in e` binds `R` in `e`; a clause binds its annotation atoms in
its branch (not in the annotations' positions).

These are not the renamings of def:atom-renaming and def:region-renaming
(`AtomRen`, `RegRen`), which rewrite every occurrence, binders included. The
two agree on a term none of whose binders binds the replaced name
(`Expr.openAtom_eq_rename`, `Expr.openRegion_eq_rename`,
`Expr.openAtoms_eq_mapLocs`), and def:singlybound gives that hypothesis at the
redex of each rule that opens a binder (`SinglyBound.letloc_binder_free`,
`SinglyBound.letregion_binder_free`, `SinglyBound.case_binder_free`).
-/
import SoCal.StaticDefs

namespace SoCal

/-! ### Atom opening -/

mutual
/-- Simultaneous atom opening `e{L⃗_f/L⃗'}` along the pairs `ps` (first match):
every free occurrence of an atom `L'_h` replaced by `L_{f,h}`. Under a binder
of an atom the pairs for that atom are dropped. -/
def Expr.openAtoms : List (Atom × Atom) → Expr → Expr
  | ps, .val v => .val (v.mapLocs (Loc.mapAtom (Atom.renameVec ps)))
  | ps, .app fn ls vs =>
    .app fn (ls.map (Loc.mapAtom (Atom.renameVec ps)))
      (vs.map (Val.mapLocs (Loc.mapAtom (Atom.renameVec ps))))
  | ps, .datacon K l vs =>
    .datacon K (l.mapAtom (Atom.renameVec ps)) (vs.map (Val.mapLocs (Loc.mapAtom (Atom.renameVec ps))))
  | ps, .letE x t e₁ e₂ =>
    .letE x (t.mapLoc (Loc.mapAtom (Atom.renameVec ps))) (e₁.openAtoms ps) (e₂.openAtoms ps)
  | ps, .letloc l le e =>
    .letloc l (le.mapLocs (Loc.mapAtom (Atom.renameVec ps)) id)
      (e.openAtoms (ps.filter (·.1 ≠ l.atom)))
  | ps, .letregion R τ e => .letregion R τ (e.openAtoms ps)
  | ps, .case v pats => .case (v.mapLocs (Loc.mapAtom (Atom.renameVec ps))) (Pat.listOpenAtoms ps pats)
def Pat.listOpenAtoms : List (Atom × Atom) → List Pat → List Pat
  | _, [] => []
  | ps, p :: pats => p.openAtoms ps :: Pat.listOpenAtoms ps pats
def Pat.openAtoms : List (Atom × Atom) → Pat → Pat
  | ps, .mk K bs e => .mk K bs (e.openAtoms (ps.filter (·.1 ∉ bs.map (·.2.loc.atom))))
end

/-- Atom opening `e{L_f/L}`: every free occurrence of `L` in `e` replaced by
`L_f`. -/
def Expr.openAtom (L Lf : Atom) (e : Expr) : Expr := e.openAtoms [(L, Lf)]

/-! ### Region opening -/

mutual
/-- Region opening `e{R_f/R}`: every free occurrence of `R` in `e` (the region
of a position, a `start` form's region) replaced by `R_f`. A `letregion R`
keeps its name and its body. -/
def Expr.openRegion (R Rf : Region) : Expr → Expr
  | .val v => .val (v.mapLocs (RegRen.loc R Rf))
  | .app fn ls vs => .app fn (ls.map (RegRen.loc R Rf)) (vs.map (Val.mapLocs (RegRen.loc R Rf)))
  | .datacon K l vs => .datacon K (RegRen.loc R Rf l) (vs.map (Val.mapLocs (RegRen.loc R Rf)))
  | .letE x t e₁ e₂ => .letE x (t.mapLoc (RegRen.loc R Rf)) (e₁.openRegion R Rf) (e₂.openRegion R Rf)
  | .letloc l le e =>
    .letloc (RegRen.loc R Rf l) (le.mapLocs (RegRen.loc R Rf) (Region.rename R Rf)) (e.openRegion R Rf)
  | .letregion R' τ e => .letregion R' τ (if R' = R then e else e.openRegion R Rf)
  | .case v pats => .case (v.mapLocs (RegRen.loc R Rf)) (Pat.listOpenRegion R Rf pats)
def Pat.listOpenRegion (R Rf : Region) : List Pat → List Pat
  | [] => []
  | p :: pats => p.openRegion R Rf :: Pat.listOpenRegion R Rf pats
def Pat.openRegion (R Rf : Region) : Pat → Pat
  | .mk K bs e => .mk K (bs.map fun b => (b.1, b.2.mapLoc (RegRen.loc R Rf))) (e.openRegion R Rf)
end

/-! ### Agreement with the renamings on a term that does not rebind the name -/

theorem Atom.renameVec_of_not_mem {ps : List (Atom × Atom)} {a : Atom} (h : ∀ p ∈ ps, p.1 ≠ a) :
    Atom.renameVec ps a = a := by
  unfold Atom.renameVec
  rw [List.find?_eq_none.2 fun p hp => by simpa using h p hp]

theorem Atom.renameVec_nil (a : Atom) : Atom.renameVec [] a = a := rfl

theorem Atom.renameVec_single (L Lf : Atom) : Atom.renameVec [(L, Lf)] = Atom.rename L Lf := by
  funext a
  by_cases h : a = L
  · subst h; simp [Atom.renameVec, Atom.rename]
  · simp [Atom.renameVec, Atom.rename, h, Ne.symm h]

theorem Loc.mapAtom_of_fix {f : Atom → Atom} {l : Loc} (h : f l.atom = l.atom) : l.mapAtom f = l := by
  cases l; simp_all [Loc.mapAtom]

mutual
/-- The simultaneous opening is the textual replacement when no replaced atom
is a binder of the term. -/
theorem Expr.openAtoms_eq_mapLocs : ∀ (e : Expr) (ps : List (Atom × Atom)),
    (∀ p ∈ ps, p.1 ∉ e.atomBinders.map Prod.fst) →
    e.openAtoms ps = e.mapLocs (Loc.mapAtom (Atom.renameVec ps)) id
  | .val _, _, _ => rfl
  | .app _ _ _, _, _ => rfl
  | .datacon _ _ _, _, _ => rfl
  | .letE x t e₁ e₂, ps, h => by
    simp only [Expr.openAtoms, Expr.mapLocs]
    rw [Expr.openAtoms_eq_mapLocs e₁ ps fun p hp hm => h p hp (by simp [Expr.atomBinders] at hm ⊢; exact Or.inl hm),
      Expr.openAtoms_eq_mapLocs e₂ ps fun p hp hm => h p hp (by simp [Expr.atomBinders] at hm ⊢; exact Or.inr hm)]
  | .letloc l le e, ps, h => by
    have hl : ∀ p ∈ ps, p.1 ≠ l.atom := fun p hp he => h p hp (by simp [Expr.atomBinders, he])
    have hf : ps.filter (·.1 ≠ l.atom) = ps := List.filter_eq_self.2 fun p hp => by simpa using hl p hp
    simp only [Expr.openAtoms, Expr.mapLocs, hf]
    rw [Expr.openAtoms_eq_mapLocs e ps fun p hp hm => h p hp (by simp [Expr.atomBinders] at hm ⊢; exact Or.inr hm),
      Loc.mapAtom_of_fix (Atom.renameVec_of_not_mem hl)]
  | .letregion R τ e, ps, h => by
    simp only [Expr.openAtoms, Expr.mapLocs, id]
    rw [Expr.openAtoms_eq_mapLocs e ps fun p hp hm => h p hp (by simpa [Expr.atomBinders] using hm)]
  | .case v pats, ps, h => by
    simp only [Expr.openAtoms, Expr.mapLocs]
    rw [Pat.listOpenAtoms_eq_mapLocs pats ps fun p hp hm => h p hp (by simpa [Expr.atomBinders] using hm)]
theorem Pat.listOpenAtoms_eq_mapLocs : ∀ (pats : List Pat) (ps : List (Atom × Atom)),
    (∀ p ∈ ps, p.1 ∉ (Pat.listAtomBinders pats).map Prod.fst) →
    Pat.listOpenAtoms ps pats = Pat.listMapLocs (Loc.mapAtom (Atom.renameVec ps)) id pats
  | [], _, _ => rfl
  | .mk K bs e :: pats, ps, h => by
    have hb : ∀ p ∈ ps, p.1 ∉ bs.map (·.2.loc.atom) := fun p hp hm => h p hp (by
      simp only [Pat.listAtomBinders, Pat.atomBinders, List.map_append, List.map_map, List.mem_append]
      exact Or.inl (Or.inl (by simpa [Function.comp_def] using hm)))
    have hf : ps.filter (·.1 ∉ bs.map (·.2.loc.atom)) = ps :=
      List.filter_eq_self.2 fun p hp => by simpa using hb p hp
    have hbs : bs.map (fun b => (b.1, b.2.mapLoc (Loc.mapAtom (Atom.renameVec ps)))) = bs := by
      conv_rhs => rw [← List.map_id bs]
      refine List.map_congr_left fun b hbm => ?_
      have : (b.2.loc).mapAtom (Atom.renameVec ps) = b.2.loc :=
        Loc.mapAtom_of_fix (Atom.renameVec_of_not_mem fun p hp he =>
          hb p hp (List.mem_map.2 ⟨b, hbm, he.symm⟩))
      simp [LTy.mapLoc, this]
    simp only [Pat.listOpenAtoms, Pat.openAtoms, Pat.listMapLocs, Pat.mapLocs, hf, hbs]
    rw [Expr.openAtoms_eq_mapLocs e ps fun p hp hm => h p hp (by
        simp only [Pat.listAtomBinders, Pat.atomBinders, List.map_append, List.mem_append]
        exact Or.inl (Or.inr hm)),
      Pat.listOpenAtoms_eq_mapLocs pats ps fun p hp hm => h p hp (by
        simp only [Pat.listAtomBinders, List.map_append, List.mem_append]
        exact Or.inr hm)]
end

/-- Atom opening is the atom renaming of def:atom-renaming on a term none of
whose binders binds the atom. -/
theorem Expr.openAtom_eq_rename {L : Atom} (Lf : Atom) {e : Expr}
    (h : L ∉ e.atomBinders.map Prod.fst) : e.openAtom L Lf = AtomRen.expr L Lf e := by
  unfold Expr.openAtom
  rw [Expr.openAtoms_eq_mapLocs e _ (by simpa using h), Atom.renameVec_single]
  rfl

mutual
/-- Region opening is the region renaming of def:region-renaming on a term
none of whose `letregion`s binds the region. -/
theorem Expr.openRegion_eq_rename (R Rf : Region) : ∀ e : Expr,
    R ∉ e.regionBinders.map Prod.fst → e.openRegion R Rf = RegRen.expr R Rf e
  | .val _, _ => rfl
  | .app _ _ _, _ => rfl
  | .datacon _ _ _, _ => rfl
  | .letE x t e₁ e₂, h => by
    simp only [Expr.regionBinders, List.map_append, List.mem_append, not_or] at h
    simp only [Expr.openRegion, RegRen.expr, Expr.mapLocs]
    rw [Expr.openRegion_eq_rename R Rf e₁ h.1, Expr.openRegion_eq_rename R Rf e₂ h.2]; rfl
  | .letloc l le e, h => by
    simp only [Expr.regionBinders] at h
    simp only [Expr.openRegion, RegRen.expr, Expr.mapLocs]
    rw [Expr.openRegion_eq_rename R Rf e h]; rfl
  | .letregion R' τ e, h => by
    simp only [Expr.regionBinders, List.map_cons, List.mem_cons, not_or] at h
    have hne : R' ≠ R := fun he => h.1 he.symm
    simp only [Expr.openRegion, RegRen.expr, Expr.mapLocs, hne, if_false, Region.rename]
    rw [Expr.openRegion_eq_rename R Rf e h.2]; rfl
  | .case v pats, h => by
    simp only [Expr.regionBinders] at h
    simp only [Expr.openRegion, RegRen.expr, Expr.mapLocs]
    rw [Pat.listOpenRegion_eq_rename R Rf pats h]
theorem Pat.listOpenRegion_eq_rename (R Rf : Region) : ∀ pats : List Pat,
    R ∉ (Pat.listRegionBinders pats).map Prod.fst →
    Pat.listOpenRegion R Rf pats = Pat.listMapLocs (RegRen.loc R Rf) (Region.rename R Rf) pats
  | [], _ => rfl
  | .mk K bs e :: pats, h => by
    simp only [Pat.listRegionBinders, Pat.regionBinders, List.map_append, List.mem_append, not_or] at h
    simp only [Pat.listOpenRegion, Pat.openRegion, Pat.listMapLocs, Pat.mapLocs]
    rw [Expr.openRegion_eq_rename R Rf e h.1, Pat.listOpenRegion_eq_rename R Rf pats h.2]; rfl
end

/-! ### Opening nothing -/

theorem Loc.mapAtom_renameVec_nil : Loc.mapAtom (Atom.renameVec []) = id := by
  funext l; rfl

theorem Val.mapLocs_id' : Val.mapLocs id = id := by
  funext v; cases v <;> rfl

theorem LocExpr.mapLocs_id' : ∀ le : LocExpr, le.mapLocs id id = le
  | .start _ _ => rfl
  | .advTags _ _ => rfl
  | .after _ => rfl
  | .advField _ _ _ _ => rfl

mutual
/-- Opening along no pair changes nothing. -/
theorem Expr.openAtoms_nil : ∀ e : Expr, e.openAtoms [] = e
  | .val v => by simp [Expr.openAtoms, Loc.mapAtom_renameVec_nil, Val.mapLocs_id']
  | .app _ ls vs => by
    simp [Expr.openAtoms, Loc.mapAtom_renameVec_nil, Val.mapLocs_id']
  | .datacon _ l vs => by
    simp [Expr.openAtoms, Loc.mapAtom_renameVec_nil, Val.mapLocs_id', Loc.mapAtom, Atom.renameVec_nil]
  | .letE x t e₁ e₂ => by
    simp [Expr.openAtoms, Loc.mapAtom_renameVec_nil, Expr.openAtoms_nil e₁, Expr.openAtoms_nil e₂,
      LTy.mapLoc]
  | .letloc l le e => by
    simp [Expr.openAtoms, Loc.mapAtom_renameVec_nil, Expr.openAtoms_nil e, LocExpr.mapLocs_id']
  | .letregion R τ e => by simp [Expr.openAtoms, Expr.openAtoms_nil e]
  | .case v pats => by
    simp [Expr.openAtoms, Loc.mapAtom_renameVec_nil, Val.mapLocs_id', Pat.listOpenAtoms_nil pats]
theorem Pat.listOpenAtoms_nil : ∀ pats : List Pat, Pat.listOpenAtoms [] pats = pats
  | [] => rfl
  | .mk K bs e :: pats => by
    simp [Pat.listOpenAtoms, Pat.openAtoms, Expr.openAtoms_nil e, Pat.listOpenAtoms_nil pats]
end

/-- The opening of `L` stops at a `letloc` that binds `L`: its continuation is
unchanged. -/
theorem Expr.openAtom_letloc_same (L Lf : Atom) (ρ : Pos) (le : LocExpr) (e : Expr) :
    (Expr.letloc ⟨L, ρ⟩ le e).openAtom L Lf =
      .letloc ⟨L, ρ⟩ (le.mapLocs (Loc.mapAtom (Atom.renameVec [(L, Lf)])) id) e := by
  simp [Expr.openAtom, Expr.openAtoms, Expr.openAtoms_nil]

/-- The opening of `R` stops at a `letregion` that binds `R`. -/
theorem Expr.openRegion_letregion_same (R Rf : Region) (τ : Ty) (e : Expr) :
    (Expr.letregion R τ e).openRegion R Rf = .letregion R τ e := by
  simp [Expr.openRegion]

/-! ### Binders of an opened term

Opening renames no binder: the opened term binds the atoms and the regions the
term binds. -/

mutual
theorem Expr.rb_openAtoms : ∀ (e : Expr) (ps : List (Atom × Atom)),
    (e.openAtoms ps).regionBinders.map Prod.fst = e.regionBinders.map Prod.fst
  | .val _, _ => rfl
  | .app _ _ _, _ => rfl
  | .datacon _ _ _, _ => rfl
  | .letE x t e₁ e₂, ps => by
    simp only [Expr.openAtoms, Expr.regionBinders, List.map_append]
    rw [Expr.rb_openAtoms e₁, Expr.rb_openAtoms e₂]
  | .letloc _ _ e, ps => by simp only [Expr.openAtoms, Expr.regionBinders]; exact Expr.rb_openAtoms e _
  | .letregion R τ e, ps => by
    simp only [Expr.openAtoms, Expr.regionBinders, List.map_cons]; rw [Expr.rb_openAtoms e ps]
  | .case _ pats, ps => by simp only [Expr.openAtoms, Expr.regionBinders]; exact Pat.rb_listOpenAtoms pats ps
theorem Pat.rb_listOpenAtoms : ∀ (pats : List Pat) (ps : List (Atom × Atom)),
    (Pat.listRegionBinders (Pat.listOpenAtoms ps pats)).map Prod.fst =
      (Pat.listRegionBinders pats).map Prod.fst
  | [], _ => rfl
  | .mk K bs e :: pats, ps => by
    simp only [Pat.listOpenAtoms, Pat.openAtoms, Pat.listRegionBinders, Pat.regionBinders, List.map_append]
    rw [Expr.rb_openAtoms e, Pat.rb_listOpenAtoms pats ps]
end

theorem Expr.rb_openAtom (e : Expr) (L Lf : Atom) :
    (e.openAtom L Lf).regionBinders.map Prod.fst = e.regionBinders.map Prod.fst :=
  Expr.rb_openAtoms e _

mutual
theorem Expr.rb_openRegion (R Rf : Region) : ∀ e : Expr,
    (e.openRegion R Rf).regionBinders.map Prod.fst = e.regionBinders.map Prod.fst
  | .val _ => rfl
  | .app _ _ _ => rfl
  | .datacon _ _ _ => rfl
  | .letE x t e₁ e₂ => by
    simp only [Expr.openRegion, Expr.regionBinders, List.map_append]
    rw [Expr.rb_openRegion R Rf e₁, Expr.rb_openRegion R Rf e₂]
  | .letloc _ _ e => by simp only [Expr.openRegion, Expr.regionBinders]; exact Expr.rb_openRegion R Rf e
  | .letregion R' τ e => by
    simp only [Expr.openRegion, Expr.regionBinders, List.map_cons]
    split_ifs
    · rfl
    · rw [Expr.rb_openRegion R Rf e]
  | .case _ pats => by simp only [Expr.openRegion, Expr.regionBinders]; exact Pat.rb_listOpenRegion R Rf pats
theorem Pat.rb_listOpenRegion (R Rf : Region) : ∀ pats : List Pat,
    (Pat.listRegionBinders (Pat.listOpenRegion R Rf pats)).map Prod.fst =
      (Pat.listRegionBinders pats).map Prod.fst
  | [] => rfl
  | .mk K bs e :: pats => by
    simp only [Pat.listOpenRegion, Pat.openRegion, Pat.listRegionBinders, Pat.regionBinders, List.map_append]
    rw [Expr.rb_openRegion R Rf e, Pat.rb_listOpenRegion R Rf pats]
end

mutual
theorem Expr.abFst_openAtoms : ∀ (e : Expr) (ps : List (Atom × Atom)),
    (e.openAtoms ps).atomBinders.map Prod.fst = e.atomBinders.map Prod.fst
  | .val _, _ => rfl
  | .app _ _ _, _ => rfl
  | .datacon _ _ _, _ => rfl
  | .letE x t e₁ e₂, ps => by
    simp only [Expr.openAtoms, Expr.atomBinders, List.map_append]
    rw [Expr.abFst_openAtoms e₁, Expr.abFst_openAtoms e₂]
  | .letloc _ _ e, ps => by
    simp only [Expr.openAtoms, Expr.atomBinders, List.map_cons]; rw [Expr.abFst_openAtoms e _]
  | .letregion R τ e, ps => by
    simp only [Expr.openAtoms, Expr.atomBinders]; exact Expr.abFst_openAtoms e ps
  | .case _ pats, ps => by simp only [Expr.openAtoms, Expr.atomBinders]; exact Pat.abFst_listOpenAtoms pats ps
theorem Pat.abFst_listOpenAtoms : ∀ (pats : List Pat) (ps : List (Atom × Atom)),
    (Pat.listAtomBinders (Pat.listOpenAtoms ps pats)).map Prod.fst =
      (Pat.listAtomBinders pats).map Prod.fst
  | [], _ => rfl
  | .mk K bs e :: pats, ps => by
    simp only [Pat.listOpenAtoms, Pat.openAtoms, Pat.listAtomBinders, Pat.atomBinders, List.map_append,
      List.map_map]
    rw [Expr.abFst_openAtoms e, Pat.abFst_listOpenAtoms pats ps]
    rfl
end

mutual
theorem Expr.abFst_openRegion (R Rf : Region) : ∀ e : Expr,
    (e.openRegion R Rf).atomBinders.map Prod.fst = e.atomBinders.map Prod.fst
  | .val _ => rfl
  | .app _ _ _ => rfl
  | .datacon _ _ _ => rfl
  | .letE x t e₁ e₂ => by
    simp only [Expr.openRegion, Expr.atomBinders, List.map_append]
    rw [Expr.abFst_openRegion R Rf e₁, Expr.abFst_openRegion R Rf e₂]
  | .letloc _ _ e => by
    simp only [Expr.openRegion, Expr.atomBinders, List.map_cons]; rw [Expr.abFst_openRegion R Rf e]; rfl
  | .letregion R' τ e => by
    simp only [Expr.openRegion, Expr.atomBinders]
    split_ifs
    · rfl
    · exact Expr.abFst_openRegion R Rf e
  | .case _ pats => by simp only [Expr.openRegion, Expr.atomBinders]; exact Pat.abFst_listOpenRegion R Rf pats
theorem Pat.abFst_listOpenRegion (R Rf : Region) : ∀ pats : List Pat,
    (Pat.listAtomBinders (Pat.listOpenRegion R Rf pats)).map Prod.fst =
      (Pat.listAtomBinders pats).map Prod.fst
  | [] => rfl
  | .mk K bs e :: pats => by
    simp only [Pat.listOpenRegion, Pat.openRegion, Pat.listAtomBinders, Pat.atomBinders, List.map_append,
      List.map_map]
    rw [Expr.abFst_openRegion R Rf e, Pat.abFst_listOpenRegion R Rf pats]
    rfl
end

/-! ### def:singlybound: the consumed binder's name is not rebound in its scope -/

theorem Pat.atomBinders_sublist_listAtomBinders {p : Pat} : ∀ {pats : List Pat}, p ∈ pats →
    p.atomBinders.Sublist (Pat.listAtomBinders pats)
  | q :: pats, h => by
    simp only [Pat.listAtomBinders]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.sublist_append_left _ _
    · exact (Pat.atomBinders_sublist_listAtomBinders h).trans (List.sublist_append_right _ _)

/-- The atom a `letloc` binds is bound by no binder of its continuation. -/
theorem SinglyBound.letloc_binder_free {l : Loc} {le : LocExpr} {e : Expr} {FD : List FunDecl}
    {L₀ : Atom} {R₀ : Region} (h : SinglyBound (.letloc l le e) FD L₀ R₀) :
    l.atom ∉ e.atomBinders.map Prod.fst := by
  have hnd := (List.nodup_append.1 (List.nodup_append.1 h.1).1).1
  simp only [Expr.atomBinders, List.map_cons, List.nodup_cons] at hnd
  exact hnd.1

/-- The region a `letregion` binds is bound by no `letregion` of its body. -/
theorem SinglyBound.letregion_binder_free {R : Region} {τ : Ty} {e : Expr} {FD : List FunDecl}
    {L₀ : Atom} {R₀ : Region} (h : SinglyBound (.letregion R τ e) FD L₀ R₀) :
    R ∉ e.regionBinders.map Prod.fst := by
  have hnd := (List.nodup_append.1 (List.nodup_append.1 h.2.1).1).1
  simp only [Expr.regionBinders, List.map_cons, List.nodup_cons] at hnd
  exact hnd.1

/-- No annotation atom of a clause is bound by a binder of its branch. -/
theorem SinglyBound.case_binder_free {v : Val} {pats : List Pat} {K : Con} {bs : List (Var × LTy)}
    {eκ : Expr} {FD : List FunDecl} {L₀ : Atom} {R₀ : Region}
    (h : SinglyBound (.case v pats) FD L₀ R₀) (hmem : Pat.mk K bs eκ ∈ pats) :
    ∀ a ∈ bs.map (·.2.loc.atom), a ∉ eκ.atomBinders.map Prod.fst := by
  have hnd := (List.nodup_append.1 (List.nodup_append.1 h.1).1).1
  simp only [Expr.atomBinders] at hnd
  have hsub := (Pat.atomBinders_sublist_listAtomBinders hmem).map Prod.fst
  have hnd' := hnd.sublist hsub
  simp only [Pat.atomBinders, List.map_append, List.map_map] at hnd'
  intro a ha hm
  exact (List.nodup_append.1 hnd').2.2 a (by simpa [Function.comp_def] using ha) a hm rfl

/-- At a singly bound `letloc`, opening its continuation is renaming it. -/
theorem SinglyBound.openAtom_eq {l : Loc} {le : LocExpr} {e : Expr} {FD : List FunDecl}
    {L₀ : Atom} {R₀ : Region} (h : SinglyBound (.letloc l le e) FD L₀ R₀) (Lf : Atom) :
    e.openAtom l.atom Lf = AtomRen.expr l.atom Lf e :=
  Expr.openAtom_eq_rename Lf h.letloc_binder_free

/-- At a singly bound `letregion`, opening its body is renaming it. -/
theorem SinglyBound.openRegion_eq {R : Region} {τ : Ty} {e : Expr} {FD : List FunDecl}
    {L₀ : Atom} {R₀ : Region} (h : SinglyBound (.letregion R τ e) FD L₀ R₀) (Rf : Region) :
    e.openRegion R Rf = RegRen.expr R Rf e :=
  Expr.openRegion_eq_rename R Rf e h.letregion_binder_free

/-- At a singly bound `case`, opening the selected branch along the clause's
annotation atoms is renaming it. -/
theorem SinglyBound.openAtoms_eq {v : Val} {pats : List Pat} {K : Con} {bs : List (Var × LTy)}
    {eκ : Expr} {FD : List FunDecl} {L₀ : Atom} {R₀ : Region}
    (h : SinglyBound (.case v pats) FD L₀ R₀) (hmem : Pat.mk K bs eκ ∈ pats) (Lfs : List Atom) :
    eκ.openAtoms ((bs.map (·.2.loc.atom)).zip Lfs) =
      eκ.mapLocs (Loc.mapAtom (Atom.renameVec ((bs.map (·.2.loc.atom)).zip Lfs))) id :=
  Expr.openAtoms_eq_mapLocs eκ _ fun p hp =>
    h.case_binder_free hmem p.1 (List.of_mem_zip hp).1

end SoCal
