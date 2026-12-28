/-
lem:inert-restore: restoring inert keys restores store well-formedness.
-/
import SoCal.Results.Restriction

namespace SoCal

variable {DD : Decls} {Θ : Theta}

/-- `A^{+Q}`: `A` with every key of `Q` restored at `φ`. -/
def AEnv.restoreSet (A : AEnv) (Q : Finset Region) : AEnv := fun R => if R ∈ Q then some .unstarted else A R

/-- Restoring keys `A` does not carry moves no location observation. -/
theorem aobs_restore_loc {A : AEnv} {Q : Finset Region} (hQ : ∀ R ∈ Q, A R = none) {ρ : Pos} {E : Loc} :
    AObs DD Θ (A.restoreSet Q) ρ (.loc E) ↔ AObs DD Θ A ρ (.loc E) := by
  unfold AObs
  by_cases h : ρ.region ∈ Q
  · simp [AEnv.restoreSet, h, hQ _ h]
  · simp [AEnv.restoreSet, h]

/-- lem:inert-restore (Restoring an inert key restores store well-formedness).
Let `Σ;C;A;N;U ⊢wf M;S`, let `Q_r` be a finite set of regions none of which is
a key of `A`, and let `M` resolve no location in the family of any
`R_d ∈ Q_r`. Then `Σ;C;A^{+Q_r};N;U ⊢wf M;S`. Neither `⊢wfdecl` nor the
write-log condition on `S` is needed (stronger). -/
theorem lem_inert_restore {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {M : MEnv} {S : Store}
    (h : StoreWF DD Θ Sg C A N U M S) {Q : Finset Region} (hQ : ∀ R ∈ Q, A R = none)
    (hM : ∀ R ∈ Q, ∀ Lx π, RegPath DD Θ R π → ¬ MDef DD Θ M ⟨Lx, ⟨R, π⟩⟩) :
    StoreWF DD Θ Sg C (A.restoreSet Q) N U M S := by
  have hobs : ∀ ρ E, AObs DD Θ (A.restoreSet Q) ρ (.loc E) ↔ AObs DD Θ A ρ (.loc E) :=
    fun _ _ => aobs_restore_loc hQ
  obtain ⟨hcomplete, hcons, ⟨hun, hentry⟩, hnur, hwalk, hcover, hdisj, ⟨hch₁, hch₂, hch₃⟩, hmax, hnode,
    hcut, hstr, hmf, hcross⟩ := h
  refine ⟨hcomplete, hcons, ⟨fun R hR Lx π hπ => ?_, fun ρ hρ E hE => ?_⟩, hnur, hwalk, hcover, hdisj,
    ⟨hch₁, hch₂, fun ρ E hE => hch₃ ρ E ((hobs ρ E).1 hE)⟩, fun ρ E hE => hmax ρ E ((hobs ρ E).1 hE),
    hnode, hcut, fun ρ E hE => hstr ρ E ((hobs ρ E).1 hE), fun ρ E hE => hmf ρ E ((hobs ρ E).1 hE),
    hcross⟩
  · by_cases hq : R ∈ Q
    · exact hM R hq Lx π hπ
    · simp only [AEnv.restoreSet, hq, if_false] at hR
      exact hun R hR Lx π hπ
  · have hE' := (hobs ρ E).1 hE
    obtain ⟨F, L, hF, -, -⟩ := hE'.2.resolve_left (fun ⟨_, h⟩ => by cases h)
    exact hentry ρ ⟨by simp [hF], hE'.1⟩ E hE'

end SoCal
