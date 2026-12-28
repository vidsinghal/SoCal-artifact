/-
Syntax facts for admission compatibility: the region binders of a term, their
scope (def:singlybound's counting form), and the occurrence lists of subterms.

Only the base syntax functions (`SoCal.Syntax`, `SoCal.Names`,
`SoCal.StaticDefs`) are read. The lemmas are proved here directly, without
importing `Results/SyntaxFacts.lean`, which depends on the progress
development.
-/
import SoCal.StaticDefs

namespace SoCal.RegionAlloc

open SoCal

/-- The regions a term's `letregion` binders bind (`B(e)`). -/
def binds (e : Expr) : List Region := e.regionBinders.map Prod.fst

/-- The regions a clause's `letregion` binders bind. -/
def pbinds (p : Pat) : List Region := p.regionBinders.map Prod.fst

/-- The regions occurring in a clause: those of its locations (binder
annotations included) and its bare regions. -/
def patRegions (p : Pat) : List Region := locRegions p.locs ++ p.bareRegions

/-- Scope discipline of def:singlybound, main-expression form: every region
binder's name occurs in the term exactly once more than in the binder's body. -/
def Scoped (e : Expr) : Prop :=
  ∀ rb ∈ e.regionBinders, e.regions.count rb.1 = rb.2.regions.count rb.1 + 1

/-- The same, for a clause. -/
def PScoped (p : Pat) : Prop :=
  ∀ rb ∈ p.regionBinders, (patRegions p).count rb.1 = rb.2.regions.count rb.1 + 1

/-! ### The list functions over clause vectors are flat maps -/

theorem listRegionBinders_eq : ∀ ps : List Pat, Pat.listRegionBinders ps = ps.flatMap Pat.regionBinders
  | [] => rfl
  | p :: ps => by simp [Pat.listRegionBinders, listRegionBinders_eq ps]

theorem listAtomBinders_eq : ∀ ps : List Pat, Pat.listAtomBinders ps = ps.flatMap Pat.atomBinders
  | [] => rfl
  | p :: ps => by simp [Pat.listAtomBinders, listAtomBinders_eq ps]

theorem listLetregions_eq : ∀ ps : List Pat, Pat.listLetregions ps = ps.flatMap Pat.letregions
  | [] => rfl
  | p :: ps => by simp [Pat.listLetregions, listLetregions_eq ps]

theorem listLocs_eq : ∀ ps : List Pat, Pat.listLocs ps = ps.flatMap Pat.locs
  | [] => rfl
  | p :: ps => by simp [Pat.listLocs, listLocs_eq ps]

theorem listBareRegions_eq : ∀ ps : List Pat, Pat.listBareRegions ps = ps.flatMap Pat.bareRegions
  | [] => rfl
  | p :: ps => by simp [Pat.listBareRegions, listBareRegions_eq ps]

theorem sublist_flatMap_of_mem {α β : Type} (f : α → List β) :
    ∀ {l : List α} {a : α}, a ∈ l → (f a).Sublist (l.flatMap f)
  | [], _, h => absurd h (List.not_mem_nil)
  | b :: l, a, h => by
    rw [List.flatMap_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.sublist_append_left _ _
    · exact (sublist_flatMap_of_mem f h).trans (List.sublist_append_right _ _)

/-! ### Counting occurrences in the immediate subterms -/

theorem count_letE (x : Var) (t : LTy) (e₁ e₂ : Expr) (r : Region) :
    (Expr.letE x t e₁ e₂).regions.count r =
      [t.loc.pos.region].count r + e₁.regions.count r + e₂.regions.count r := by
  simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
    List.count_append, List.count_cons, List.count_nil]
  omega

theorem count_letloc (l : Loc) (le : LocExpr) (e : Expr) (r : Region) :
    (Expr.letloc l le e).regions.count r =
      (locRegions (l :: le.locs) ++ le.bareRegions).count r + e.regions.count r := by
  simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
    List.count_append, List.count_cons]
  omega

theorem count_letregion (R : Region) (τ : Ty) (e : Expr) (r : Region) :
    (Expr.letregion R τ e).regions.count r = [R].count r + e.regions.count r := by
  simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.count_append,
    List.count_cons, List.count_nil]
  omega

theorem count_case (v : Val) (ps : List Pat) (r : Region) :
    (Expr.case v ps).regions.count r =
      (locRegions v.locs).count r + (ps.map fun p => (patRegions p).count r).sum := by
  simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, listLocs_eq, listBareRegions_eq,
    List.map_append, List.count_append]
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.map_append, List.count_append, List.map_cons, List.sum_cons,
      patRegions, locRegions] at ih ⊢
    omega

theorem count_pat (K : Con) (bs : List (Var × LTy)) (e : Expr) (r : Region) :
    (patRegions (.mk K bs e)).count r = (locRegions (bs.map (·.2.loc))).count r + e.regions.count r := by
  simp only [patRegions, Pat.locs, Pat.bareRegions, Expr.regions, locRegions, List.map_append,
    List.count_append]
  omega

theorem le_sum_of_mem {α : Type} (f : α → ℕ) : ∀ {l : List α} {a : α}, a ∈ l → f a ≤ (l.map f).sum
  | [], _, h => absurd h List.not_mem_nil
  | b :: l, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := le_sum_of_mem f h; simp only [List.map_cons, List.sum_cons]; omega

theorem count_case_ge {v : Val} {ps : List Pat} {p : Pat} (hp : p ∈ ps) (r : Region) :
    (patRegions p).count r ≤ (Expr.case v ps).regions.count r := by
  rw [count_case]
  have := le_sum_of_mem (fun p => (patRegions p).count r) hp
  omega

/-! ### Lower bound: a binder occurs once more than in its body -/

mutual
theorem lb_expr : ∀ (e : Expr) (rb : Region × Expr), rb ∈ e.regionBinders →
    rb.2.regions.count rb.1 + 1 ≤ e.regions.count rb.1
  | .val _, _, h => by simp [Expr.regionBinders] at h
  | .app .., _, h => by simp [Expr.regionBinders] at h
  | .datacon .., _, h => by simp [Expr.regionBinders] at h
  | .letE x t e₁ e₂, rb, h => by
    simp only [Expr.regionBinders, List.mem_append] at h
    rw [count_letE]
    rcases h with h | h
    · have := lb_expr e₁ rb h; omega
    · have := lb_expr e₂ rb h; omega
  | .letloc l le e, rb, h => by
    simp only [Expr.regionBinders] at h
    rw [count_letloc]
    have := lb_expr e rb h; omega
  | .letregion R τ e, rb, h => by
    simp only [Expr.regionBinders, List.mem_cons] at h
    rw [count_letregion]
    rcases h with rfl | h
    · simp; omega
    · have := lb_expr e rb h; omega
  | .case v ps, rb, h => by
    simp only [Expr.regionBinders] at h
    rw [listRegionBinders_eq, List.mem_flatMap] at h
    obtain ⟨p, hp, h⟩ := h
    have h1 := lb_pat p rb h
    have h2 := count_case_ge (v := v) hp rb.1
    omega
theorem lb_pat : ∀ (p : Pat) (rb : Region × Expr), rb ∈ p.regionBinders →
    rb.2.regions.count rb.1 + 1 ≤ (patRegions p).count rb.1
  | .mk K bs e, rb, h => by
    simp only [Pat.regionBinders] at h
    rw [count_pat]
    have := lb_expr e rb h; omega
end

theorem mem_regions_of_binds {e : Expr} {R : Region} (h : R ∈ binds e) : R ∈ e.regions := by
  simp only [binds, List.mem_map] at h
  obtain ⟨rb, hrb, rfl⟩ := h
  have := lb_expr e rb hrb
  exact List.count_pos_iff.1 (by omega)

theorem mem_patRegions_of_pbinds {p : Pat} {R : Region} (h : R ∈ pbinds p) : R ∈ patRegions p := by
  simp only [pbinds, List.mem_map] at h
  obtain ⟨rb, hrb, rfl⟩ := h
  have := lb_pat p rb hrb
  exact List.count_pos_iff.1 (by omega)

/-! ### Scope is inherited by subterms -/

/-- The generic inheritance step: a sub-object whose counts are bounded by the
whole's, and whose binders are the whole's, inherits the counting condition. -/
theorem scoped_of_le {B B' : List (Region × Expr)} {X Y : List Region}
    (hS : ∀ rb ∈ B, Y.count rb.1 = rb.2.regions.count rb.1 + 1)
    (hsub : ∀ rb ∈ B', rb ∈ B) (hle : ∀ r, X.count r ≤ Y.count r)
    (hlb : ∀ rb ∈ B', rb.2.regions.count rb.1 + 1 ≤ X.count rb.1) :
    ∀ rb ∈ B', X.count rb.1 = rb.2.regions.count rb.1 + 1 := by
  intro rb h
  have := hS rb (hsub rb h); have := hle rb.1; have := hlb rb h; omega

theorem Scoped.letE₁ {x : Var} {t : LTy} {e₁ e₂ : Expr} (h : Scoped (.letE x t e₁ e₂)) : Scoped e₁ :=
  scoped_of_le h (fun rb h => by simp [Expr.regionBinders, h])
    (fun r => by rw [count_letE]; omega) (fun rb h => lb_expr e₁ rb h)

theorem Scoped.letE₂ {x : Var} {t : LTy} {e₁ e₂ : Expr} (h : Scoped (.letE x t e₁ e₂)) : Scoped e₂ :=
  scoped_of_le h (fun rb h => by simp [Expr.regionBinders, h])
    (fun r => by rw [count_letE]; omega) (fun rb h => lb_expr e₂ rb h)

theorem Scoped.letloc {l : Loc} {le : LocExpr} {e : Expr} (h : Scoped (.letloc l le e)) : Scoped e :=
  scoped_of_le h (fun rb h => by simpa [Expr.regionBinders] using h)
    (fun r => by rw [count_letloc]; omega) (fun rb h => lb_expr e rb h)

theorem Scoped.letregion {R : Region} {τ : Ty} {e : Expr} (h : Scoped (.letregion R τ e)) : Scoped e :=
  scoped_of_le h (fun rb h => by simp [Expr.regionBinders, h])
    (fun r => by rw [count_letregion]; omega) (fun rb h => lb_expr e rb h)

theorem Scoped.case {v : Val} {ps : List Pat} {p : Pat} (h : Scoped (.case v ps)) (hp : p ∈ ps) :
    PScoped p :=
  scoped_of_le h (fun rb h => by
      simp only [Expr.regionBinders, listRegionBinders_eq, List.mem_flatMap]; exact ⟨p, hp, h⟩)
    (fun r => count_case_ge hp r) (fun rb h => lb_pat p rb h)

theorem PScoped.body {K : Con} {bs : List (Var × LTy)} {e : Expr} (h : PScoped (.mk K bs e)) :
    Scoped e :=
  scoped_of_le h (fun rb h => by simpa [Pat.regionBinders] using h)
    (fun r => by rw [count_pat]; omega) (fun rb h => lb_expr e rb h)

/-- In `let x : τ̂ = e₁ in e₂`, a region bound in `e₁` occurs neither in the
continuation `e₂` nor in the annotation `τ̂`: all its occurrences but the binder
stand in the binder's body, inside `e₁`. -/
theorem Scoped.letE_out {x : Var} {t : LTy} {e₁ e₂ : Expr} (h : Scoped (.letE x t e₁ e₂))
    {R : Region} (hR : R ∈ binds e₁) : R ∉ e₂.regions ∧ t.loc.pos.region ≠ R := by
  simp only [binds, List.mem_map] at hR
  obtain ⟨rb, hrb, rfl⟩ := hR
  have h1 := h rb (by simp [Expr.regionBinders, hrb])
  have h2 := lb_expr e₁ rb hrb
  rw [count_letE] at h1
  constructor
  · intro hm
    have := List.count_pos_iff.2 hm
    omega
  · intro he
    have : [t.loc.pos.region].count rb.1 = 1 := by simp [he]
    omega

/-! ### Occurrence lists of subterms -/

theorem regions_letE₁ {x : Var} {t : LTy} {e₁ e₂ : Expr} {r : Region} (h : r ∈ e₁.regions) :
    r ∈ (Expr.letE x t e₁ e₂).regions := by
  have := List.count_pos_iff.2 h
  exact List.count_pos_iff.1 (by rw [count_letE]; omega)

theorem regions_letE₂ {x : Var} {t : LTy} {e₁ e₂ : Expr} {r : Region} (h : r ∈ e₂.regions) :
    r ∈ (Expr.letE x t e₁ e₂).regions := by
  have := List.count_pos_iff.2 h
  exact List.count_pos_iff.1 (by rw [count_letE]; omega)

theorem regions_letloc {l : Loc} {le : LocExpr} {e : Expr} {r : Region} (h : r ∈ e.regions) :
    r ∈ (Expr.letloc l le e).regions := by
  have := List.count_pos_iff.2 h
  exact List.count_pos_iff.1 (by rw [count_letloc]; omega)

theorem regions_letregion {R : Region} {τ : Ty} {e : Expr} {r : Region} (h : r ∈ e.regions) :
    r ∈ (Expr.letregion R τ e).regions := by
  have := List.count_pos_iff.2 h
  exact List.count_pos_iff.1 (by rw [count_letregion]; omega)

theorem regions_letregion_self (R : Region) (τ : Ty) (e : Expr) :
    R ∈ (Expr.letregion R τ e).regions := by
  simp [Expr.regions, Expr.bareRegions]

theorem regions_case {v : Val} {ps : List Pat} {p : Pat} (hp : p ∈ ps) {r : Region}
    (h : r ∈ patRegions p) : r ∈ (Expr.case v ps).regions := by
  have := List.count_pos_iff.2 h
  have := count_case_ge (v := v) hp r
  exact List.count_pos_iff.1 (by omega)

theorem regions_pat {K : Con} {bs : List (Var × LTy)} {e : Expr} {r : Region} (h : r ∈ e.regions) :
    r ∈ patRegions (.mk K bs e) := by
  have := List.count_pos_iff.2 h
  exact List.count_pos_iff.1 (by rw [count_pat]; omega)

theorem regions_of_loc {e : Expr} {l : Loc} (h : l ∈ e.locs) : l.pos.region ∈ e.regions := by
  simp only [Expr.regions, locRegions, List.mem_append, List.mem_map]
  exact Or.inl ⟨l, h, rfl⟩

theorem patRegions_of_binder {K : Con} {bs : List (Var × LTy)} {e : Expr} {b : Var × LTy}
    (hb : b ∈ bs) : b.2.loc.pos.region ∈ patRegions (.mk K bs e) := by
  simp only [patRegions, Pat.locs, locRegions, List.map_append, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl ⟨b.2.loc, ⟨b, hb, rfl⟩, rfl⟩)

/-! ### Binder lists of subterms -/

theorem binds_letE (x : Var) (t : LTy) (e₁ e₂ : Expr) :
    binds (.letE x t e₁ e₂) = binds e₁ ++ binds e₂ := by
  simp [binds, Expr.regionBinders]

theorem binds_letloc (l : Loc) (le : LocExpr) (e : Expr) : binds (.letloc l le e) = binds e := by
  simp [binds, Expr.regionBinders]

theorem binds_letregion (R : Region) (τ : Ty) (e : Expr) :
    binds (.letregion R τ e) = R :: binds e := by
  simp [binds, Expr.regionBinders]

theorem binds_case (v : Val) (ps : List Pat) : binds (.case v ps) = ps.flatMap pbinds := by
  simp [binds, Expr.regionBinders, listRegionBinders_eq, List.map_flatMap]; rfl

theorem pbinds_mk (K : Con) (bs : List (Var × LTy)) (e : Expr) : pbinds (.mk K bs e) = binds e := by
  simp [binds, pbinds, Pat.regionBinders]

theorem binds_val (v : Val) : binds (.val v) = [] := by simp [binds, Expr.regionBinders]
theorem binds_app (f : Var) (ls : List Loc) (vs : List Val) : binds (.app f ls vs) = [] := by
  simp [binds, Expr.regionBinders]
theorem binds_datacon (K : Con) (l : Loc) (vs : List Val) : binds (.datacon K l vs) = [] := by
  simp [binds, Expr.regionBinders]

theorem pbinds_sub_case {ps : List Pat} {p : Pat} (hp : p ∈ ps) {R : Region} (h : R ∈ pbinds p) :
    R ∈ ps.flatMap pbinds := List.mem_flatMap.2 ⟨p, hp, h⟩

theorem nodup_pbinds_of_case {ps : List Pat} {p : Pat} (hp : p ∈ ps) (h : (ps.flatMap pbinds).Nodup) :
    (pbinds p).Nodup :=
  h.sublist (sublist_flatMap_of_mem pbinds hp)

/-- The atoms a term's `letloc` and clause binders bind. -/
def batoms (e : Expr) : List Atom := e.atomBinders.map Prod.fst
/-- The same, for a clause. -/
def pbatoms (p : Pat) : List Atom := p.atomBinders.map Prod.fst

theorem batoms_letE (x : Var) (t : LTy) (e₁ e₂ : Expr) :
    batoms (.letE x t e₁ e₂) = batoms e₁ ++ batoms e₂ := by
  simp [batoms, Expr.atomBinders]

theorem batoms_letloc (l : Loc) (le : LocExpr) (e : Expr) :
    batoms (.letloc l le e) = l.atom :: batoms e := by
  simp [batoms, Expr.atomBinders]

theorem batoms_letregion (R : Region) (τ : Ty) (e : Expr) : batoms (.letregion R τ e) = batoms e := by
  simp [batoms, Expr.atomBinders]

theorem batoms_case (v : Val) (ps : List Pat) : batoms (.case v ps) = ps.flatMap pbatoms := by
  simp [batoms, Expr.atomBinders, listAtomBinders_eq, List.map_flatMap]; rfl

theorem pbatoms_mk (K : Con) (bs : List (Var × LTy)) (e : Expr) :
    pbatoms (.mk K bs e) = bs.map (·.2.loc.atom) ++ batoms e := by
  simp [batoms, pbatoms, Pat.atomBinders, Function.comp_def]

/-! ### `letregion` annotations and binders name the same regions -/

mutual
theorem letregions_fst : ∀ e : Expr, e.letregions.map Prod.fst = binds e
  | .val _ => rfl
  | .app .. => rfl
  | .datacon .. => rfl
  | .letE _ _ e₁ e₂ => by
    simp only [Expr.letregions, List.map_append, letregions_fst e₁, letregions_fst e₂, binds_letE]
  | .letloc _ _ e => by simp only [Expr.letregions, letregions_fst e, binds_letloc]
  | .letregion R τ e => by
    simp only [Expr.letregions, List.map_cons, letregions_fst e, binds_letregion]
  | .case _ ps => by
    simp only [Expr.letregions, binds_case]
    exact listLetregions_fst ps
theorem listLetregions_fst : ∀ ps : List Pat, (Pat.listLetregions ps).map Prod.fst = ps.flatMap pbinds
  | [] => rfl
  | p :: ps => by
    simp only [Pat.listLetregions, List.map_append, List.flatMap_cons, listLetregions_fst ps,
      patLetregions_fst p]
theorem patLetregions_fst : ∀ p : Pat, p.letregions.map Prod.fst = pbinds p
  | .mk K bs e => by simp only [Pat.letregions, letregions_fst e, pbinds_mk]
end

theorem mem_binds_of_letregions {e : Expr} {R : Region} {τ : Ty} (h : (R, τ) ∈ e.letregions) :
    R ∈ binds e := by
  rw [← letregions_fst]; exact List.mem_map.2 ⟨_, h, rfl⟩

end SoCal.RegionAlloc
