/-
The positions a derivation keys stand in regions its subject names: every
node's key is a position of its own subject (a location's, or a `letregion`
binder's region), and a premise's subject occurs in its conclusion's. So
`MustAgree(D)` and `W(D)` stand in regions of `D`'s subject (lem:preservation-le's
*Reconciling* and *Restoring* readings: a region the term does not name is
neither read nor written).
-/
import SoCal.Results.LERemoval
import SoCal.Results.SubstLocKeys

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- The bare regions a node's subject names. -/
def DNode.subjBare : DNode DD FD → List Region
  | .e _ J _ => J.e.bareRegions
  | .p _ J _ => J.pat.bareRegions

theorem Pat.listBareRegions_mem {p : Pat} {ps : List Pat} (hp : p ∈ ps) {R : Region} (h : R ∈ p.bareRegions) :
    R ∈ Pat.listBareRegions ps := Pat.bareRegions_sub_list hp h

/-- A premise's bare regions occur in its conclusion's. -/
theorem DNode.child_subjBare {n c : DNode DD FD} (hc : c ∈ n.children) {R : Region}
    (hx : R ∈ c.subjBare) : R ∈ n.subjBare := by
  cases n with
  | p Θ J D =>
    cases D with
    | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      simpa [DNode.subjBare, Pat.bareRegions] using hx
  | e Θ J D =>
    cases D with
    | tVar => simp [DNode.children] at hc
    | tLoc => simp [DNode.children] at hc
    | tLet Γ Sg C A N U A' N' U' A'' N'' U'' x' τ₁ l e₁ e₂ t₂ D₁ D₂ =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;>
        simp only [DNode.subjBare, Expr.bareRegions, List.mem_append] at hx ⊢
      · exact Or.inl hx
      · exact Or.inr hx
    | tCase Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hcv Dpat =>
      simp only [DNode.children, List.mem_cons, List.mem_ofFn] at hc
      rcases hc with rfl | ⟨i, rfl⟩
      · simp [DNode.subjBare, Expr.bareRegions] at hx
      · simp only [DNode.subjBare, Expr.bareRegions] at hx ⊢
        exact Pat.listBareRegions_mem (List.getElem_mem i.2) hx
    | tData =>
      simp only [DNode.children, List.mem_append, List.mem_ofFn] at hc
      rcases hc with ⟨j, rfl⟩ | ⟨t, rfl⟩ <;> simp [DNode.subjBare, Expr.bareRegions] at hx
    | tApp =>
      simp only [DNode.children, List.mem_ofFn] at hc
      obtain ⟨i, rfl⟩ := hc
      simp [DNode.subjBare, Expr.bareRegions] at hx
    | tRegion =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      simp only [DNode.subjBare, Expr.bareRegions, List.mem_cons] at hx ⊢
      exact Or.inr hx
    | tStart | tAdvTags | tAdvField | tAfter =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      simp only [DNode.subjBare, Expr.bareRegions, List.mem_append] at hx ⊢
      exact Or.inr hx

theorem DNode.sub_subjBare : ∀ (r : List ℕ) (n m : DNode DD FD), n.subAt r = some m →
    ∀ x, x ∈ m.subjBare → x ∈ n.subjBare
  | [], n, m, h, x, hx => by simp only [DNode.subAt, Option.some.injEq] at h; subst h; exact hx
  | i :: r, n, m, h, x, hx => by
    simp only [DNode.subAt, Option.bind_eq_some_iff] at h
    obtain ⟨c, hc, h⟩ := h
    exact DNode.child_subjBare (List.mem_of_getElem? hc) (DNode.sub_subjBare r c m h x hx)

/-- A node's key is a position of its own subject. -/
theorem DNode.key_subj {m : DNode DD FD} {k : Pos} (h : m.key = some k) :
    k.region ∈ locRegions m.subjLocs ∨ k.region ∈ m.subjBare := by
  cases m with
  | p Θ J D => cases D; simp [DNode.key] at h
  | e Θ J D =>
    cases D <;> simp only [DNode.key, Option.some.injEq, reduceCtorEq] at h <;> subst h
    · -- tStart
      left; simp [DNode.subjLocs, Expr.locs, locRegions, Loc.root]
    · left; simp [DNode.subjLocs, Expr.locs, locRegions]
    · left; simp [DNode.subjLocs, Expr.locs, locRegions]
    · left; simp [DNode.subjLocs, Expr.locs, locRegions]
    · left; simp [DNode.subjLocs, Expr.locs, locRegions]
    · rename_i hout _ _ _ _ _ _ _ _ _
      left
      simp only [DNode.subjLocs, Expr.locs, locRegions, List.map_append, List.mem_append, List.mem_map]
      exact Or.inl ⟨_, List.mem_of_getElem? hout, rfl⟩
    · right; simp [DNode.subjBare, Expr.bareRegions]

/-- A position some node of `D` keys stands in a region of `D`'s subject. -/
theorem EvAtNode.region_subj {J : Judg} {D : HasType DD FD Θ J} {q : Pos} (h : EvAtNode (DNode.e _ J D) q) :
    q.region ∈ J.e.regions := by
  obtain ⟨a, m, k, hm, hk, hq⟩ := h
  rw [hq]
  simp only [Expr.regions, List.mem_append]
  rcases DNode.key_subj hk with h | h
  · left
    obtain ⟨l, hl, he⟩ := List.mem_map.1 h
    exact List.mem_map.2 ⟨l, DNode.sub_subjLocs a _ m hm l hl, he⟩
  · exact Or.inr (DNode.sub_subjBare a _ m hm _ h)

/-- `MustAgree(D)` stands in regions of `D`'s subject. -/
theorem HasType.mustAgree_region {J : Judg} (D : HasType DD FD Θ J) {q : Pos} (hq : q ∈ D.mustAgree) :
    q.region ∈ J.e.regions := (D.mustAgree_evAt q hq).region_subj

/-- `W(D)` stands in regions of `D`'s subject. -/
theorem HasType.tracesW_region {J : Judg} (D : HasType DD FD Θ J) {q : Pos} (hq : q ∈ tracesW D.traces) :
    q.region ∈ J.e.regions :=
  (W_evAt (fun t ht blk hb ev hev => D.traces_evAt t ht blk hb ev hev) hq).region_subj

end SoCal
