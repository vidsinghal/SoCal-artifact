/-
This module shows that lem:entry-provenance's "exactly one of the following
holds", read as a property of `E'` (some witnessing sequence in each case), is
false. The formalism document states the exclusion per witnessing sequence,
and in that form it holds (`lem_entry_provenance`, `ProvCase.exclusive`,
SoCal/Results/EntryProvenance).

Counterexample: declarations `τ = K` (one nullary constructor), `Θ = {R₀ ↦ τ_u,
R₁ ↦ τ}`, `ρ = R₁.ε` (RenameAtom's). The one-node derivation
`∅; ∅; ∅; A₁; {L^ρ}; ∅ ⊢ …; K L^ρ : τ@L^ρ`, with `A₁` observing `L^ρ` at `ρ`
(T-DataConstructor's own `A` premise for a nullary constructor), read from its
input boundary to its output boundary. The entry at `ρ` is `L^ρ` at both. The
empty sequence witnesses it (case 1), and so does the one replacement the
constructor makes, `L^ρ ≺ L^ρ`, its own destination written over itself
(case 3). So two of the three cases hold of the same `E'`.
-/
import SoCal.Findings.RenameAtom
import SoCal.Results.EntryProvenance

namespace SoCal.Findings.EntryProvenance

open SoCal.Findings.RenameAtom

/-- Case `i` of lem:entry-provenance read as a property of `E'`: some
witnessing sequence of lem:entry-follows falls in it. -/
def GlobalCases {DD : Decls} {FD : List FunDecl} (E : DNode DD FD) (b b' : Boundary)
    (ρ : Pos) (E₀ E' : Loc) : Prop × Prop × Prop :=
  ((∃ ss, EntrySeq E b b' ρ E₀ ss E' ∧ ProvSame E₀ E' ss),
   (∃ ss, EntrySeq E b b' ρ E₀ ss E' ∧ ProvLetloc E b b' E' ss),
   (∃ ss, EntrySeq E b b' ρ E₀ ss E' ∧ ProvCtor E b b' ρ E' ss))

/-- lem:entry-provenance with "exactly one" read of `E'` alone. -/
def Statement (DD : Decls) (FD : List FunDecl) (Θ : Theta) : Prop :=
  ∀ {J : Judg} (D : HasType DD FD Θ J), D.ClauseComplete →
    ∀ {b b' : Boundary}, FlowLe (DNode.e _ J D) b b' → ∀ {ρ : Pos} {E₀ E' : Loc},
      AObs DD Θ (BoundaryA (DNode.e _ J D) b) ρ (.loc E₀) →
      AObs DD Θ (BoundaryA (DNode.e _ J D) b') ρ (.loc E') →
      let c := GlobalCases (DNode.e _ J D) b b' ρ E₀ E'
      (c.1 ∨ c.2.1 ∨ c.2.2) ∧ ¬ (c.1 ∧ c.2.1) ∧ ¬ (c.1 ∧ c.2.2) ∧ ¬ (c.2.1 ∧ c.2.2)

def Nρ : LocSet := {⟨L, ρ⟩}

theorem hΘ : Θ₀ ρ.region = some τ := by simp [Θ₀, ρ, R₁, R₀]

theorem hAobs : AObs DD₀ Θ₀ A₁ ρ (.loc ⟨L, ρ⟩) :=
  ⟨⟨τ, hΘ, .nil _⟩, Or.inr ⟨F₁, L, by simp [A₁, ρ], by simp [F₁, ρ], rfl⟩⟩

/-- The nullary constructor at its own entry. -/
noncomputable def Dc : HasType DD₀ [] Θ₀
    ⟨Γ₀, ∅, C₀, A₁, Nρ, ∅,
      A₁.set ρ.region (.started (famDescUpdate DD₀ Θ₀ F₁ ρ.region ρ.path L)),
      ((Nρ \ ({⟨L, ρ⟩} : LocSet)) \
          {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored [] τ ∧ l = ⟨(fun _ => L) j, ρ⟩}) \
        {l | l.atom = L ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
          PathOf DD₀ τ (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'},
      ((∅ \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored [] τ ∧ l = ⟨L, ρ.child ⟨K, j⟩⟩}) \
          {l | ∃ t, t < ([] : List Ty).length - numFactored [] τ ∧ l = ⟨(fun _ => L) t, ρ⟩}) ∪ {⟨L, ρ⟩},
      .datacon K ⟨L, ρ⟩ [], ⟨τ, ⟨L, ρ⟩⟩⟩ :=
  .tData _ _ _ _ _ _ K L ρ [] τ τ [] (fun _ => L) (fun _ => L) F₁
    ⟨⟨τ, [(K, [])]⟩, List.mem_singleton_self _, rfl, List.mem_singleton_self _⟩
    hΘ (.nil _) rfl rfl
    (fun j h₁ h₂ => by simp [numFactored] at h₂; omega) (fun h => by simp at h)
    (fun k h₁ h₂ => by simp at h₂; omega) (by simp [Nρ]) (fun ⟨le, h, _⟩ => by simp [C₀] at h)
    (fun j h₁ h₂ => by simp [numFactored] at h₂; omega)
    (fun π' hπ hne => absurd (pathOf_τ hπ) hne)
    ⟨fun h => (by simp at h), fun _ => ⟨hAobs, by simp [Nρ]⟩⟩
    (fun j h₁ h₂ => by simp [numFactored] at h₂; omega) (fun t ht => by simp at ht)
    (by simp [A₁, ρ]) (fun j => Fin.elim0 (by simpa [numFactored] using j))
    (fun t => Fin.elim0 (by simpa using t))

noncomputable def E : DNode DD₀ [] := DNode.e _ _ Dc

theorem cc : Dc.ClauseComplete :=
  ⟨fun j => Fin.elim0 (by simpa [numFactored] using j), fun t => Fin.elim0 (by simpa using t)⟩

theorem edge : FlowEdge E ([], false) ([], true) := by
  refine ⟨[], E, rfl, Or.inl ⟨by simp [E, Dc, DNode.rule], ?_, rfl, rfl⟩⟩
  rintro ⟨a₀, i, h, -⟩
  simp at h

/-- The entry at `ρ` is `L^ρ` at the output: the descendant-set update at `ρ`
itself writes the destination. -/
theorem out_obs : AObs DD₀ Θ₀ (BoundaryA E ([], true)) ρ (.loc ⟨L, ρ⟩) := by
  rw [BoundaryA_at (rfl : E.subAt [] = some E)]
  simp only [ite_true, E, DNode.outA]
  refine ⟨⟨τ, hΘ, .nil _⟩, Or.inr ⟨famDescUpdate DD₀ Θ₀ F₁ ρ.region ρ.path L, L, by simp [AEnv.set], ?_, rfl⟩⟩
  simp only [famDescUpdate]
  split
  · rfl
  · rename_i h
    exact absurd ⟨τ, τ, [], hΘ, .nil _, .nil _, by simp⟩ h

theorem in_obs : AObs DD₀ Θ₀ (BoundaryA E ([], false)) ρ (.loc ⟨L, ρ⟩) := by
  rw [BoundaryA_at (rfl : E.subAt [] = some E)]
  exact hAobs

/-- Case 1 holds: the empty sequence. -/
theorem case_same : (GlobalCases E ([], false) ([], true) ρ ⟨L, ρ⟩ ⟨L, ρ⟩).1 :=
  ⟨[], rfl, rfl, rfl⟩

/-- Case 3 holds: the constructor's own replacement `L^ρ ≺ L^ρ`. -/
theorem case_ctor : (GlobalCases E ([], false) ([], true) ρ ⟨L, ρ⟩ ⟨L, ρ⟩).2.2 := by
  have hle₀ : FlowLe E ([], false) ([], false) := Relation.ReflTransGen.refl
  have hle₁ : FlowLe E ([], false) ([], true) := Relation.ReflTransGen.single edge
  refine ⟨[(⟨L, ρ⟩, [])], ⟨⟨rfl, rfl, E, rfl, ?_, ?_, hle₀, hle₁⟩, rfl⟩, ?_⟩
  · exact Or.inl ⟨rfl, rfl, hAobs⟩
  · refine ⟨⟨rfl, by simp [Nρ]⟩, fun _ => ?_, fun _ h => absurd rfl h⟩
    simp [E, Dc, DNode.outN, Nρ]
  · refine ⟨[], E, rfl, rfl, rfl, ρ, rfl, rfl, List.prefix_refl _, rfl, fun _ => rfl,
      fun h => absurd rfl h, hle₀, hle₁⟩

/-- lem:entry-provenance with "exactly one" read of `E'` alone is false. -/
theorem statement_false : ¬ Statement DD₀ [] Θ₀ := by
  intro h
  exact (h Dc cc (Relation.ReflTransGen.single edge) in_obs out_obs).2.2.1 ⟨case_same, case_ctor⟩

end SoCal.Findings.EntryProvenance
