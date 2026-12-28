/-
lem:preservation-le, *Carrying the continuation*: the scope readings. The name
a contraction renames *from* is one a binder standing in `e₁` takes, and
def:singlybound's scope discipline confines its occurrences to that binder's
body, inside `e₁`: it occurs in `e₂` nowhere, in the `let`'s annotation
nowhere, and no binder of `e₂` takes it. The redex's own typing rule keeps it
off the six input components.
-/
import SoCal.Results.TransportCallers
import SoCal.Results.FreshenScope

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### The redex's input components under a context -/

/-- The redex's own typing derivation, read down the context's `let`s, has the
whole judgment's six input components (T-Let threads them into its first
premise unchanged). (The same reading as `HasType.ctx_redex_inputs` of
`Results/WriteOnceStep`, restated here so that this module does not wait on
lem:world-adequacy.) -/
theorem HasType.redex_inputs_of_ctx {J : Judg} (D : HasType DD FD Θ J) (E : Ctx) (r : Expr)
    (he : J.e = E.fill r) : ∃ (Jr : Judg) (_ : HasType DD FD Θ Jr), Jr.e = r ∧ Jr.Γ = J.Γ ∧ Jr.Sg = J.Sg ∧
      Jr.C = J.C ∧ Jr.A = J.A ∧ Jr.N = J.N ∧ Jr.U = J.U := by
  induction E generalizing J D with
  | hole => exact ⟨J, D, he, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | letC x t E e₂ ih =>
    cases D with
    | tLet Γ Sg C A N U A' N' U' A'' N'' U'' x' τ₁ l e₁ e₂' t₂ D₁ D₂ =>
      simp only [Ctx.fill, Expr.letE.injEq] at he
      obtain ⟨Jr, Dr, h⟩ := ih D₁ he.2.2.1
      exact ⟨Jr, Dr, h⟩
    | _ => simp [Ctx.fill] at he

/-! ### Atom counts under a context -/

theorem Ctx.count_fill_atoms (E : Ctx) (r : Expr) (a : Atom) : r.atoms.count a ≤ (E.fill r).atoms.count a := by
  induction E with
  | hole => simp [Ctx.fill]
  | letC x t E e₂ ih =>
    simp only [Ctx.fill, Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append,
      List.count_append, List.count_cons] at ih ⊢
    omega

theorem Ctx.atomBinders_fill (E : Ctx) (r : Expr) {p : Atom × Expr} (h : p ∈ r.atomBinders) :
    p ∈ (E.fill r).atomBinders := by
  induction E with
  | hole => exact h
  | letC x t E e₂ ih => simp [Ctx.fill, Expr.atomBinders, ih]

/-- Scope discipline at a `let` of the whole term, atoms: an atom a binder of
the bound expression takes occurs in the continuation nowhere, is not the
annotation's atom, and is bound by no binder of the continuation. -/
theorem singlyBound_let_scope_atom {whole : Expr} {L₀ : Atom} {R₀ : Region} (hsb : SinglyBound whole FD L₀ R₀)
    (C : Ctx) {x : Var} {t : LTy} {e₁ e₂ : Expr} (hw : whole = C.fill (.letE x t e₁ e₂))
    {a : Atom} {b : Expr} (hab : (a, b) ∈ e₁.atomBinders) :
    a ∉ e₂.atoms ∧ t.loc.atom ≠ a ∧ a ∉ e₂.boundAtoms := by
  have hbin : (a, b) ∈ whole.atomBinders := by
    rw [hw]; apply Ctx.atomBinders_fill; simp [Expr.atomBinders, hab]
  have hscope := hsb.2.2.1 _ hbin
  have h₁ := Expr.count_atomBinder e₁ a b hab
  have hle := Ctx.count_fill_atoms C (.letE x t e₁ e₂) a
  rw [← hw] at hle
  have hlet : (if t.loc.atom = a then 1 else 0) + e₁.atoms.count a + e₂.atoms.count a ≤
      (Expr.letE x t e₁ e₂).atoms.count a := by
    simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append, List.count_append,
      List.count_cons, beq_iff_eq]
    split_ifs <;> omega
  simp only at hscope
  have h₂ : e₂.atoms.count a = 0 := by omega
  refine ⟨fun h => by have := List.count_pos_iff.2 h; omega, fun h => ?_, fun h => ?_⟩
  · rw [if_pos h] at hlet; omega
  · obtain ⟨⟨a', b'⟩, hb', ha'⟩ := List.mem_map.1 h
    simp only at ha'; subst ha'
    have := Expr.count_atomBinder e₂ _ b' hb'
    omega

/-- Scope discipline at a `let` of the whole term, regions: a region a binder
of the bound expression takes occurs in the continuation nowhere, is not the
annotation's region, and is bound by no binder of the continuation. -/
theorem singlyBound_let_scope_region {whole : Expr} {L₀ : Atom} {R₀ : Region} (hsb : SinglyBound whole FD L₀ R₀)
    (C : Ctx) {x : Var} {t : LTy} {e₁ e₂ : Expr} (hw : whole = C.fill (.letE x t e₁ e₂))
    {R : Region} {b : Expr} (hRb : (R, b) ∈ e₁.regionBinders) :
    R ∉ e₂.regions ∧ t.loc.pos.region ≠ R ∧ R ∉ e₂.boundRegions := by
  have hbin : (R, b) ∈ whole.regionBinders := by
    rw [hw]; apply Ctx.regionBinders_fill; simp [Expr.regionBinders, hRb]
  have hscope := hsb.2.2.2.1 _ hbin
  have h₁ := Expr.count_binder e₁ R b hRb
  have hle := Ctx.count_fill C (.letE x t e₁ e₂) R
  rw [← hw] at hle
  have hlet : (if t.loc.pos.region = R then 1 else 0) + e₁.regions.count R + e₂.regions.count R ≤
      (Expr.letE x t e₁ e₂).regions.count R := by
    simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
      List.count_append, List.count_cons, beq_iff_eq]
    split_ifs <;> omega
  simp only at hscope
  have h₂ : e₂.regions.count R = 0 := by omega
  refine ⟨fun h => by have := List.count_pos_iff.2 h; omega, fun h => ?_, fun h => ?_⟩
  · rw [if_pos h] at hlet; omega
  · obtain ⟨⟨R', b'⟩, hb', hR'⟩ := List.mem_map.1 h
    simp only at hR'; subst hR'
    have := Expr.count_binder e₂ _ b' hb'
    omega

theorem Expr.atoms_letE_left {x : Var} {t : LTy} {e₁ e₂ : Expr} {a : Atom} (h : a ∈ e₁.atoms) :
    a ∈ (Expr.letE x t e₁ e₂).atoms := by
  simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append, List.mem_cons,
    List.mem_append] at h ⊢
  exact Or.inr (Or.inl h)

theorem Expr.atoms_letE_right {x : Var} {t : LTy} {e₁ e₂ : Expr} {a : Atom} (h : a ∈ e₂.atoms) :
    a ∈ (Expr.letE x t e₁ e₂).atoms := by
  simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append, List.mem_cons,
    List.mem_append] at h ⊢
  exact Or.inr (Or.inr h)

theorem Expr.atoms_letE_ann {x : Var} {t : LTy} {e₁ e₂ : Expr} : t.loc.atom ∈ (Expr.letE x t e₁ e₂).atoms := by
  simp [Expr.atoms, Expr.locs, locAtoms]

theorem Expr.regions_letE_left {x : Var} {t : LTy} {e₁ e₂ : Expr} {R : Region} (h : R ∈ e₁.regions) :
    R ∈ (Expr.letE x t e₁ e₂).regions := by
  simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
    List.mem_cons, List.mem_append] at h ⊢
  rcases h with h | h
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)

theorem Expr.regions_letE_right {x : Var} {t : LTy} {e₁ e₂ : Expr} {R : Region} (h : R ∈ e₂.regions) :
    R ∈ (Expr.letE x t e₁ e₂).regions := by
  simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
    List.mem_cons, List.mem_append] at h ⊢
  rcases h with h | h
  · exact Or.inl (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr h)

theorem Expr.boundAtoms_atoms {e : Expr} {a : Atom} (h : a ∈ e.boundAtoms) : a ∈ e.atoms := by
  obtain ⟨⟨a', b⟩, hb, rfl⟩ := List.mem_map.1 h
  have := Expr.count_atomBinder e a' b hb
  exact List.count_pos_iff.1 (show 0 < e.atoms.count a' by omega)

/-! ### The name a contraction renames from -/

/-- The renaming a contraction induces is the identity, an atom renaming whose
source the redex's `letloc` binds and whose target the contraction freshens,
or a region renaming whose source the redex's `letregion` binds and whose
target it freshens. -/
theorem BStep.renaming_cases {whole : Expr} {S : Store} {M : MEnv} {r : Expr} {Θ' : Theta} {S' : Store}
    {M' : MEnv} {r' : Expr} (B : BStep DD FD whole Θ S M r Θ' S' M' r') :
    B.renaming = .id ∨
      (∃ L Lf b, B.renaming = .atom L Lf ∧ (L, b) ∈ r.atomBinders ∧ B.freshAtoms = [Lf]) ∨
      (∃ R Rf b, B.renaming = .region R Rf ∧ (R, b) ∈ r.regionBinders ∧ B.freshRegions = [Rf]) := by
  cases B with
  | letRegion => exact Or.inr (Or.inr ⟨_, _, _, rfl, List.mem_cons_self .., rfl⟩)
  | letLocStart => exact Or.inr (Or.inl ⟨_, _, _, rfl, List.mem_cons_self .., rfl⟩)
  | letLocTags => exact Or.inr (Or.inl ⟨_, _, _, rfl, List.mem_cons_self .., rfl⟩)
  | letLocField => exact Or.inr (Or.inl ⟨_, _, _, rfl, List.mem_cons_self .., rfl⟩)
  | letLocAfter => exact Or.inr (Or.inl ⟨_, _, _, rfl, List.mem_cons_self .., rfl⟩)
  | _ => exact Or.inl rfl

/-- The redex's own typing rule keeps the atom a `letloc` contraction renames
from off the six input components, which are the whole judgment's (T-Let
threads them into its first premise unchanged). -/
theorem BStep.renaming_atom_fresh {whole : Expr} {S : Store} {M : MEnv} {r : Expr} {Θ' : Theta} {S' : Store}
    {M' : MEnv} {r' : Expr} (B : BStep DD FD whole Θ S M r Θ' S' M' r') {L Lf : Atom}
    (hB : B.renaming = .atom L Lf) {J : Judg} (D : HasType DD FD Θ J) (E : Ctx) (he : J.e = E.fill r) :
    AtomFreshEnvs L J.Γ J.Sg J.C J.A J.N J.U := by
  obtain ⟨Jr, Dr, hr, hΓ, hSg, hC, hA, hN, hU⟩ := D.redex_inputs_of_ctx E r he
  rw [← hΓ, ← hSg, ← hC, ← hA, ← hN, ← hU]
  cases B with
  | letLocStart =>
    simp only [BStep.renaming, Renaming.atom.injEq] at hB; obtain ⟨rfl, rfl⟩ := hB
    cases Dr with
    | tStart _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfresh => simp only [Loc.root] at hr ⊢; cases hr; exact hfresh
    | _ => simp at hr
  | letLocTags =>
    simp only [BStep.renaming, Renaming.atom.injEq] at hB; obtain ⟨rfl, rfl⟩ := hB
    cases Dr with
    | tAdvTags _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfresh => cases hr; exact hfresh
    | _ => simp at hr
  | letLocField =>
    simp only [BStep.renaming, Renaming.atom.injEq] at hB; obtain ⟨rfl, rfl⟩ := hB
    cases Dr with
    | tAdvField _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfresh => cases hr; exact hfresh
    | _ => simp at hr
  | letLocAfter =>
    simp only [BStep.renaming, Renaming.atom.injEq] at hB; obtain ⟨rfl, rfl⟩ := hB
    cases Dr with
    | tAfter _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfresh => cases hr; exact hfresh
    | _ => simp at hr
  | _ => simp [BStep.renaming] at hB

/-- The redex's own T-LetRegion keeps the region a D-LetRegion contraction
renames from off the six input components. -/
theorem BStep.renaming_region_fresh {whole : Expr} {S : Store} {M : MEnv} {r : Expr} {Θ' : Theta} {S' : Store}
    {M' : MEnv} {r' : Expr} (B : BStep DD FD whole Θ S M r Θ' S' M' r') {R Rf : Region}
    (hB : B.renaming = .region R Rf) {J : Judg} (D : HasType DD FD Θ J) (E : Ctx) (he : J.e = E.fill r) :
    RegionFreshEnvs R J.Γ J.Sg J.C J.A J.N J.U := by
  obtain ⟨Jr, Dr, hr, hΓ, hSg, hC, hA, hN, hU⟩ := D.redex_inputs_of_ctx E r he
  rw [← hΓ, ← hSg, ← hC, ← hA, ← hN, ← hU]
  cases B with
  | letRegion =>
    simp only [BStep.renaming, Renaming.region.injEq] at hB; obtain ⟨rfl, rfl⟩ := hB
    cases Dr with
    | tRegion _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfresh => cases hr; exact hfresh
    | _ => simp at hr
  | _ => simp [BStep.renaming] at hB

end SoCal
