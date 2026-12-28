/-
lem:nursery-exit (removal from the pending-location set).
-/
import SoCal.Results.StraddleBack

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- The four removal forms of lem:nursery-exit, at a node `n` removing `x`:
T-DataConstructor at destination `x` (1) or with `x` one of its field-link
locations (2); T-App with `x` in its output family (3); the `N_r` subtraction of
a T-DataConstructor or a T-LetLoc-Advance-Tags at a position `x`'s properly
extends, `x` on that rule's destination or chain-root atom (4). -/
def DNode.RemovesAs : DNode DD FD → Loc → Prop
  | .e _ _ (.tData (L := L) (ρ := ρ) (τ := τ) (τs := τs) (ls := ls) ..), x =>
      x = ⟨L, ρ⟩ ∨ (∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ x = ⟨ls j, ρ⟩) ∨
      (x.atom = L ∧ x.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path), x.pos.path = ρ.path ++ κ :: π')
  | .e _ _ (.tApp (ts := ts) (lout := lout) ..), x =>
      x.atom = lout.atom ∧ ∃ π'', PathOf DD ts.res.ty π'' ∧ x.pos = lout.pos.extend π''
  | .e _ _ (.tAdvTags (L₀ := L₀) (ρ := ρ) ..), x =>
      x.atom = L₀ ∧ x.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path), x.pos.path = ρ.path ++ κ :: π'
  | _, _ => False

/-- Along an edge of `◁`, a pending location leaves only at one of the four
removal forms, at the edge's own node, from that node's input. -/
theorem FlowEdge.pending_exit {E : DNode DD FD} {u v : Boundary} (he : FlowEdge E u v) {x : Loc}
    (hu : x ∈ BoundaryN E u) (hv : x ∉ BoundaryN E v) :
    ∃ a n, E.subAt a = some n ∧ u = (a, false) ∧ n.RemovesAs x := by
  obtain ⟨a, n, hn, h⟩ := he
  rcases h with ⟨hr, hnv, rfl, rfl⟩ | ⟨hr, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ |
      ⟨hr, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨hr, k, hk, hkl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
  · -- a leaf's own transfer
    refine ⟨a, n, hn, rfl, ?_⟩
    rw [BoundaryN_at hn] at hu hv
    simp only [Bool.false_eq_true, ite_false, ite_true] at hu hv
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D with
      | tVar => simp only [DNode.outN, DNode.inN] at hu hv; exact absurd hu hv
      | tLoc => simp only [DNode.outN, DNode.inN] at hu hv; exact absurd hu hv
      | tData Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn' hl₀ hfac htags hafter hN hlink hNchain
          hbelow hAentry hUfac hUself hF Dfac Dself =>
        simp only [DNode.outN, DNode.inN] at hu hv
        simp only [DNode.RemovesAs]
        by_cases h₁ : x = ⟨L, ρ⟩
        · exact Or.inl h₁
        · by_cases h₂ : ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ x = ⟨ls j, ρ⟩
          · exact Or.inr (Or.inl h₂)
          · right; right
            have h₃ : x ∈ {l : Loc | l.atom = L ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
                PathOf DD τ (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'} := by
              by_contra h₃; exact hv ⟨⟨⟨hu, h₁⟩, h₂⟩, h₃⟩
            obtain ⟨hA', hr', κ, π', -, -, hp⟩ := h₃
            exact ⟨hA', hr', κ, π', hp⟩
      | tApp Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink hA
          hlinks hsrcs hothers Dargs =>
        simp only [DNode.outN, DNode.inN] at hu hv
        simp only [DNode.RemovesAs]
        by_contra h; exact hv ⟨hu, h⟩
      | _ => simp [DNode.rule] at hr
  · -- into a continuation premise: only T-LetLoc-Advance-Tags subtracts
    refine ⟨a, n, hn, rfl, ?_⟩
    cases n with
    | p Θ J D =>
      exfalso; cases D
      rw [BoundaryN_at hn] at hu; rw [BoundaryN_child hn (k := 0) (c := .e _ _ _) rfl] at hv
      exact hv hu
    | e Θ J D =>
      cases D with
      | tAdvTags Γ Sg C A N U A'' N'' U' L L' L₀ ρb K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
          hothers hfresh hN'' hres hF D =>
        rw [BoundaryN_at hn] at hu; rw [BoundaryN_child hn (k := 0) (c := .e _ _ D) rfl] at hv
        simp only [Bool.false_eq_true, ite_false, DNode.inN] at hu hv
        simp only [DNode.RemovesAs]
        have h₃ : x ∈ {l : Loc | l.atom = L₀ ∧ l.pos.region = ρb.region ∧ ∃ (κ : Key) (π' : Path),
            PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρb.path ++ κ :: π'} := by
          by_contra h₃; exact hv ⟨Or.inl hu, h₃⟩
        obtain ⟨hA', hr', κ, π', -, -, hp⟩ := h₃
        exact ⟨hA', hr', κ, π', hp⟩
      | tStart =>
        exfalso
        rw [BoundaryN_at hn] at hu; rw [BoundaryN_child hn (k := 0) (c := .e _ _ _) rfl] at hv
        exact hv (Or.inl hu)
      | tAdvField =>
        exfalso
        rw [BoundaryN_at hn] at hu; rw [BoundaryN_child hn (k := 0) (c := .e _ _ _) rfl] at hv
        exact hv (Or.inl hu)
      | tAfter =>
        exfalso
        rw [BoundaryN_at hn] at hu; rw [BoundaryN_child hn (k := 0) (c := .e _ _ _) rfl] at hv
        exact hv (Or.inl hu)
      | tRegion =>
        exfalso
        rw [BoundaryN_at hn] at hu; rw [BoundaryN_child hn (k := 0) (c := .e _ _ _) rfl] at hv
        exact hv hu
      | _ => simp [DNode.rule] at hr
  · exfalso
    cases n with
    | p Θ J D =>
      cases D
      rw [BoundaryN_at hn, BoundaryN_child hn (k := 0) (c := .e _ _ _) rfl] at *; exact hv hu
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr <;>
        (rw [BoundaryN_at hn, BoundaryN_child hn (k := 0) (c := .e _ _ _) rfl] at *; exact hv hu)
  · exfalso
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      rw [BoundaryN_at hn, BoundaryN_child hn (k := 0) (c := .e _ _ _) rfl] at *; exact hv hu
  · exfalso
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      rw [BoundaryN_child hn (k := 0) (c := .e _ _ _) rfl] at hu
      rw [BoundaryN_child hn (k := 1) (c := .e _ _ _) rfl] at hv
      exact hv (by simpa [DNode.outN, DNode.inN] using hu)
  · exfalso
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      rw [BoundaryN_at hn, BoundaryN_child hn (k := 1) (c := .e _ _ _) rfl] at *; exact hv hu
  · exfalso
    obtain ⟨c, hc⟩ : ∃ c, n.children[k]? = some c := ⟨_, List.getElem?_eq_getElem hkl⟩
    rw [BoundaryN_at hn, BoundaryN_child hn hc] at *
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [DNode.children, List.getElem?_cons_succ, List.getElem?_ofFn] at hc
      split at hc
      · cases hc; exact hv hu
      · cases hc
  · exfalso
    obtain ⟨c, hc⟩ : ∃ c, n.children[k]? = some c := ⟨_, List.getElem?_eq_getElem hkl⟩
    rw [BoundaryN_at hn, BoundaryN_child hn hc] at *
    cases n with
    | p Θ J D => cases D; simp [DNode.rule] at hr
    | e Θ J D =>
      cases D <;> simp [DNode.rule] at hr
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [DNode.children, List.getElem?_cons_succ, List.getElem?_ofFn] at hc
      split at hc
      · cases hc; exact hv hu
      · cases hc

/-- Between two boundaries of `⪯`, a location present at the first and absent at
the second leaves along some edge between them. -/
theorem FlowLe.pending_leaves {E : DNode DD FD} {u w : Boundary} (h : FlowLe E u w) {y : Loc}
    (hy : y ∈ BoundaryN E u) (hy' : y ∉ BoundaryN E w) :
    ∃ u' v', FlowLe E u u' ∧ FlowEdge E u' v' ∧ FlowLe E v' w ∧ y ∈ BoundaryN E u' ∧ y ∉ BoundaryN E v' := by
  induction h with
  | refl => exact absurd hy hy'
  | tail hc he ih =>
    rename_i c w
    by_cases hc' : y ∈ BoundaryN E c
    · exact ⟨c, w, hc, he, .refl, hc', hy'⟩
    · obtain ⟨u', v', h₁, h₂, h₃, h₄, h₅⟩ := ih hc'
      exact ⟨u', v', h₁, h₂, h₃.tail he, h₄, h₅⟩

/-- lem:nursery-exit (Removal from the pending-location set). Let `D` be a
clause-complete derivation of the expression judgment and `L_x^{R.π}` stand in
its input `N` and not in its output. Then some rule of `D` removes it (an edge
of `◁` drops it), and every rule that does is one of the four forms
(`DNode.RemovesAs`). -/
theorem lem_nursery_exit {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) {x : Loc}
    (hin : x ∈ J.N) (hout : x ∉ J.N') :
    (∃ u v, FlowEdge (DNode.e _ J D) u v ∧ x ∈ BoundaryN (DNode.e _ J D) u ∧
      x ∉ BoundaryN (DNode.e _ J D) v) ∧
    ∀ u v, FlowEdge (DNode.e _ J D) u v → x ∈ BoundaryN (DNode.e _ J D) u →
      x ∉ BoundaryN (DNode.e _ J D) v →
      ∃ a n, (DNode.e _ J D).subAt a = some n ∧ u = (a, false) ∧ n.RemovesAs x := by
  refine ⟨?_, fun u v he hu hv => he.pending_exit hu hv⟩
  have hcc' : (DNode.e _ J D).CC := hcc
  have hb : (([], false) : Boundary) ∈ Boundaries (DNode.e _ J D) :=
    ⟨rfl, fun ⟨a₀, i, h, _⟩ => by simp at h⟩
  have hle := (flow_sandwich (DNode.e _ J D) hcc' _ hb).2
  have h₁ : x ∈ BoundaryN (DNode.e _ J D) ([], false) := by
    rw [BoundaryN_at (show (DNode.e _ J D).subAt [] = some (DNode.e _ J D) from rfl)]; exact hin
  have h₂ : x ∉ BoundaryN (DNode.e _ J D) ([], true) := by
    rw [BoundaryN_at (show (DNode.e _ J D).subAt [] = some (DNode.e _ J D) from rfl)]; exact hout
  obtain ⟨u, v, -, he, -, hu, hv⟩ := hle.pending_leaves h₁ h₂
  exact ⟨u, v, he, hu, hv⟩

end SoCal
