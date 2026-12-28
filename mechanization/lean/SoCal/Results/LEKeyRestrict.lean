/-
lem:preservation-le, *Carrying the continuation*, lem:weaken-c's key and value
restrictions at a single added key. `C` at a judgment is the root's with the
entries of the enclosing `letloc`s (lem:cenv), each at a fresh key and naming
only atoms of the subject; so a key whose atom occurs in neither the root's
`C` nor the root's subject is at no rule's destination, output, output-family
position or chain root. The value restriction is carried as a hypothesis
about the derivation's T-App nodes, read off their judgments.
-/
import SoCal.Results.StrandedChain
import SoCal.Results.WeakenC
import SoCal.Results.DerivStructure

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- A `letloc`'s bound atom occurs in its subject. -/
theorem DNode.letloc_key_atom {n : DNode DD FD} {l : Loc} {le : LocExpr} (h : n.letlocEntry = some (l, le)) :
    l.atom ∈ n.subjAtoms := by
  cases n with
  | p Θ J D => cases D; simp [DNode.letlocEntry] at h
  | e Θ J D =>
    cases D <;> simp only [DNode.letlocEntry, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
      (obtain ⟨rfl, rfl⟩ := h
       simp [DNode.subjAtoms, Expr.atoms, locAtoms, Expr.locs, Loc.root])

/-- The root's entries stand at every judgment below it. -/
theorem DNode.cAlong_mono : ∀ (a : List ℕ) (n : DNode DD FD) {k : Loc} {le : LocExpr},
    n.inC k = some le → n.cAlong a k = some le
  | [], n, k, le, h => h
  | i :: a, n, k, le, h => by
    simp only [DNode.cAlong]
    cases hc : n.children[i]? with
    | none => exact h
    | some c =>
      simp only
      apply DNode.cAlong_mono a c
      rw [n.children_inC (List.mem_of_getElem? hc), DNode.childC]
      cases hl : n.letlocEntry with
      | none => exact h
      | some p =>
        obtain ⟨l, le'⟩ := p
        simp only
        have hfr := n.letlocEntry_fresh hl
        have hkl : k ≠ l := fun he => by rw [he, hfr] at h; cases h
        rw [Function.update_of_ne hkl]; exact h

/-- Every atom of `C` at a judgment is one of the root's `C` or of the root's
subject. -/
theorem DNode.cAlong_atoms : ∀ (a : List ℕ) (n : DNode DD FD) {x : Atom},
    x ∈ (n.cAlong a).atoms → x ∈ n.inC.atoms ∨ x ∈ n.subjAtoms
  | [], n, x, h => Or.inl h
  | i :: a, n, x, h => by
    simp only [DNode.cAlong] at h
    cases hc : n.children[i]? with
    | none => rw [hc] at h; exact Or.inl h
    | some c =>
      rw [hc] at h
      have hmem := List.mem_of_getElem? hc
      rcases DNode.cAlong_atoms a c h with h | h
      · rw [n.children_inC hmem, DNode.childC] at h
        cases hl : n.letlocEntry with
        | none => rw [hl] at h; exact Or.inl h
        | some p =>
          obtain ⟨l, le⟩ := p
          rw [hl] at h
          rcases CEnv.atoms_update h with h | rfl | h
          · exact Or.inl h
          · exact Or.inr (DNode.letloc_key_atom hl)
          · exact Or.inr (DNode.letloc_le_atoms hl h)
      · exact Or.inr (DNode.child_subjAtoms hmem h)

/-- A node's own `C` (as `CRootOK` reads it). -/
theorem DNode.cenv_eq_inC (n : DNode DD FD) : n.cenv = n.inC := by cases n <;> rfl

/-- lem:weaken-c's restrictions 2 and 3, where every entry `C₁` adds against
the root's `C` is at a key whose atom occurs in neither the root's `C` nor its
subject: restriction 2 holds outright, and restriction 3 holds where no added
entry names, as its predecessor, a non-root output-family position of a T-App
node (read at the node's judgment, whose located type is `τ@L_out^{ρ_out}`).
The T-App clause of `hadd` quantifies over the node's own
`Θ` (nodes under a T-LetRegion carry an extended `Θ`), not the root's. -/
theorem CRootOK.of_fresh {C₁ : CEnv} (root : DNode DD FD)
    (hadd : ∀ k le, C₁ k = some le → root.inC k = none →
      k.atom ∉ root.inC.atoms ∧ k.atom ∉ root.subjAtoms ∧
      ∀ Θn a J (D : HasType DD FD Θn J), root.subAt a = some (.e _ J D) → (DNode.e _ J D).rule = .tApp →
        ∀ πc, PathOf DD J.t.ty πc → πc ≠ [] → le.pred ≠ some ⟨J.t.loc.atom, J.t.loc.pos.extend πc⟩) :
    CRootOK C₁ root := by
  intro a m hm
  show NodeCOK C₁ m.cenv m
  rw [DNode.cenv_eq_inC]
  have hmC : m.inC = root.cAlong a := (DNode.inC_cAlong root a m hm)
  have hsubj : ∀ x, x ∈ m.subjAtoms → x ∈ root.subjAtoms := DNode.sub_subjAtoms a root m hm
  -- an entry added against `m`'s own `C` is added against the root's
  have hroot : ∀ k le, C₁ k = some le → m.inC k = none → root.inC k = none := by
    intro k le h₁ h₂
    cases h : root.inC k with
    | none => rfl
    | some le' => rw [hmC, DNode.cAlong_mono a root h] at h₂; cases h₂
  have hnoadv : ∀ k : Loc, k.atom ∈ root.subjAtoms → NoAdvAdded C₁ m.inC k := by
    intro k hk le h₁ h₂; exact absurd hk (hadd k le h₁ (hroot k le h₁ h₂)).2.1
  have hnoadvC : ∀ k : Loc, k.atom ∈ m.inC.atoms → NoAdvAdded C₁ m.inC k := by
    intro k hk le h₁ h₂
    obtain ⟨hkC, hke, -⟩ := hadd k le h₁ (hroot k le h₁ h₂)
    rw [hmC] at hk
    rcases DNode.cAlong_atoms a root hk with h | h
    · exact absurd h hkC
    · exact absurd h hke
  cases m with
  | p _ J D => cases D; trivial
  | e Θn J D =>
    cases D with
    | tData Γ Sg C A N U K L ρ vs τ τR τs ls ls' F =>
      exact hnoadv _ (hsubj _ (by simp [DNode.subjAtoms, Expr.atoms, locAtoms, Expr.locs]))
    | tApp Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout =>
      have hlo : lout.atom ∈ root.subjAtoms := by
        apply hsubj
        simp only [DNode.subjAtoms, Expr.atoms, locAtoms, Expr.locs, List.map_append, List.mem_append,
          List.mem_map]
        exact Or.inl ⟨lout, List.mem_of_getElem? hout, rfl⟩
      refine ⟨hnoadv _ hlo, fun πc hπ hne => ⟨hnoadv _ hlo, ?_⟩⟩
      intro k le h₁ h₂
      exact (hadd k le h₁ (hroot k le h₁ h₂)).2.2 _ a _ _ hm rfl πc hπ hne
    | tAdvTags Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot' =>
      rcases chainRoot_atom hroot' with h | h
      · apply hnoadv
        simp only at h ⊢
        rw [h]
        exact hsubj _ (by simp [DNode.subjAtoms, Expr.atoms, locAtoms, Expr.locs, LocExpr.locs])
      · exact hnoadvC _ h
    | _ => trivial

end SoCal

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- `CRootOK.of_fresh`'s hypothesis moves across a node-for-node
correspondence that keeps every judgment's `C`, subject and located type.
The T-App clause of `hadd` quantifies over the node's own `Θ`. -/
theorem CRootOK.of_fresh_corr {fe : Judg → Judg} {fp : PJudg → PJudg} {C₁ : CEnv} {J₀ J₀' : Judg}
    {D₀ : HasType DD FD Θ J₀} {D₀' : HasType DD FD Θ J₀'}
    (hc : DNode.Corr fe fp (DNode.e _ _ D₀) (DNode.e _ _ D₀'))
    (hfe : ∀ J, (fe J).C = J.C ∧ (fe J).e = J.e ∧ (fe J).t = J.t)
    (hadd : ∀ k le, C₁ k = some le → J₀.C k = none →
      k.atom ∉ J₀.C.atoms ∧ k.atom ∉ J₀.e.atoms ∧
      ∀ Θn a J (D : HasType DD FD Θn J), (DNode.e _ _ D₀).subAt a = some (.e _ J D) → (DNode.e _ J D).rule = .tApp →
        ∀ πc, PathOf DD J.t.ty πc → πc ≠ [] → le.pred ≠ some ⟨J.t.loc.atom, J.t.loc.pos.extend πc⟩) :
    CRootOK C₁ (DNode.e _ _ D₀') := by
  have hroot : J₀' = fe J₀ := by
    obtain ⟨m', hm', -, hj⟩ := (hc []).1 _ rfl
    simp only [DNode.subAt, Option.some.injEq] at hm'; subst hm'; exact hj
  obtain ⟨hC, he, -⟩ := hfe J₀
  apply CRootOK.of_fresh
  intro k le h₁ h₂
  simp only [DNode.inC, DNode.subjAtoms, hroot, hC, he] at h₂ ⊢
  obtain ⟨hk1, hk2, hv⟩ := hadd k le h₁ h₂
  refine ⟨hk1, hk2, fun Θn' a J' D' hm' hr πc hπ hne => ?_⟩
  obtain ⟨m, hm⟩ := (hc a).2 _ hm'
  obtain ⟨m'', hm'', hrule, hj⟩ := (hc a).1 m hm
  rw [hm'] at hm''; cases hm''
  cases m with
  | p _ J D => simp [DNode.JRel] at hj
  | e Θn J D =>
    simp only [DNode.JRel] at hj
    subst hj
    rw [(hfe J).2.2] at hπ ⊢
    exact hv _ a J D hm (hrule.trans hr) πc hπ hne

end SoCal
