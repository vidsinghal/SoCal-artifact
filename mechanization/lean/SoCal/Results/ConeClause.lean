/-
The cone clause of def:reduct-package, item rp:aenv, at a D-App step, and its
inductive checks through lem:preservation-le.
`lem_preservation_ap_package`, `LEReconcile` and `LEAssembly` read it. The
document states the clause inline in rp:aenv and gives it no name; the names here are the
mechanization's.

`A'''` is the package's exhibited environment, `Ao` the output `A_oρ` it is
compared with, `lout` the call's output location, `Ab` the call's own input
allocation environment, and `C° = coneIn(ρ_out)`.

* `ConeWeak` (the observation half of the clause): at every position `A'''` agrees
  with `Ao`, or the position is in `C°` and `A'''` observes `L_out^q` there.
  It is inductive (`coneWeak_step`): le's transported `A'''` satisfies it given
  the inner one. On its own it does not give le's reconciliation what it needs. At an
  outer layer, a key of `C°` where the two disagree needs the corollary's three
  conditions at `D₂`'s input, and `ConeWeak` does not provide them.
* `ConeEx` (below) is the clause as adopted: `ConeStrong` with lr's exemption;
  `coneEx_step` is its inductive check through le.
* `ConeStrong`: `ConeWeak`, and wherever the two disagree, the corollary's
  three conditions hold at the output (relative to `Ab`). It is inductive
  (`coneStrong_step`, through the corollary's blocking fact `cone_W` and
  `cone_out`). It gives the reconciliation its agreement at every key of
  `MustAgree(D₂)` (`coneStrong_agree`, from cor:call-cone-agreement's
  conclusion). D-App's own package meets it (`coneStrong_ap`), and a case
  returning its own output meets it trivially (`coneStrong_refl`).
-/
import SoCal.Results.CallCone
import SoCal.Results.ApTransport

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- The observation half of the cone clause. -/
def ConeWeak (DD : Decls) (Θ : Theta) (A''' Ao : AEnv) (lout : Loc) : Prop :=
  ∀ q, ObsEq DD Θ A''' Ao q ∨ (q ∈ coneIn DD Θ lout.pos ∧ AObs DD Θ A''' q (.loc ⟨lout.atom, q⟩))

/-- The strengthened clause: the weak one, and the corollary's three conditions
at the output wherever the two disagree. -/
def ConeStrong (DD : Decls) (Θ : Theta) (Ab A''' Ao : AEnv) (No : LocSet) (lout : Loc) : Prop :=
  ConeWeak DD Θ A''' Ao lout ∧ ((∃ q, ¬ ObsEq DD Θ A''' Ao q) → ConeInv DD Θ lout Ab Ao No)

/-- A case returning its own output meets both clauses. -/
theorem coneStrong_refl {Ab A : AEnv} {No : LocSet} {lout : Loc} : ConeStrong DD Θ Ab A A No lout :=
  ⟨fun _ => Or.inl fun _ => Iff.rfl, fun ⟨_, h⟩ => absurd (fun _ => Iff.rfl) h⟩

/-- The weak clause is inductive through le's transport of `D₂`: `A₁` and `Ao`
are `D₂`'s input and output, `A₁'''` the replacement input, `A'''` the
transported output (`TOut`). -/
theorem coneWeak_step {J : Judg} (D₂ : HasType DD FD Θ J) (hcc : D₂.ClauseComplete) {A₁''' A''' : AEnv}
    {lout : Loc} (hout : TOut (DD := DD) (Θ := Θ) J.A J.A' A₁''' A''' (tracesW D₂.traces))
    (hin : ConeWeak DD Θ A₁''' J.A lout) : ConeWeak DD Θ A''' J.A' lout := by
  intro q
  by_cases hq : q ∈ tracesW D₂.traces
  · exact Or.inl (hout.1 q hq)
  · obtain ⟨t, ht⟩ := D₂.traces_nonempty hcc
    have hav : AvoidsKey t q := fun blk hb o hw => hq ⟨t, ht, blk, hb, o, hw⟩
    have hunch := D₂.obs_unchanged t ht q hav
    rcases hin q with h | ⟨hC, hl⟩
    · exact Or.inl fun o => (hout.2.1 q hq o).trans ((h o).trans (hunch o).symm)
    · exact Or.inr ⟨hC, (hout.2.1 q hq _).2 hl⟩

/-- The strengthened clause is inductive through the same transport. Where the
two still disagree, `D₂` wrote nothing in `C` (else it wrote all of `C`, the
corollary's blocking fact `cone_W`, and the written keys agree); so the three
conditions reach its output (`cone_out`). -/
theorem coneStrong_step {Ab : AEnv} {lout : Loc} {τR τo : Ty} (hAb : AObs DD Θ Ab lout.pos (.loc lout))
    (hR : Θ lout.pos.region = some τR) (hτ : TypeAt DD τR lout.pos.path τo)
    {J : Judg} (D₂ : HasType DD FD Θ J) (hcc : D₂.ClauseComplete) (hfree : FreeAtom (DNode.e _ J D₂) lout.atom)
    {A₁''' A''' : AEnv} (hout : TOut (DD := DD) (Θ := Θ) J.A J.A' A₁''' A''' (tracesW D₂.traces))
    (hin : ConeStrong DD Θ Ab A₁''' J.A J.N lout) : ConeStrong DD Θ Ab A''' J.A' J.N' lout := by
  refine ⟨coneWeak_step D₂ hcc hout hin.1, fun ⟨q, hq⟩ => ?_⟩
  -- a disagreement at the output: `q` unwritten, a disagreement at the input, in `C°`
  have hqW : q ∉ tracesW D₂.traces := fun h => hq (hout.1 q h)
  obtain ⟨t, ht⟩ := D₂.traces_nonempty hcc
  have hav : AvoidsKey t q := fun blk hb o hw => hqW ⟨t, ht, blk, hb, o, hw⟩
  have hunch := D₂.obs_unchanged t ht q hav
  have hq₁ : ¬ ObsEq DD Θ A₁''' J.A q := fun h =>
    hq fun o => (hout.2.1 q hqW o).trans ((h o).trans (hunch o).symm)
  have hinv := hin.2 ⟨q, hq₁⟩
  have hqC : q ∈ coneIn DD Θ lout.pos := by
    rcases hin.1 q with h | ⟨h, -⟩
    · exact absurd h hq₁
    · exact h
  have hnone : ∀ q' ∈ descKeys DD Θ lout.pos, q' ∉ tracesW D₂.traces :=
    fun q' h₁ h₂ => hqW (cone_W hAb hR hτ D₂ hcc hfree hinv q' h₁ h₂ hqC.1)
  exact cone_out D₂ hcc hfree hinv hnone

/-- What the strengthened clause gives le's reconciliation: agreement at every
key of `MustAgree(D₂)`, given cor:call-cone-agreement's conclusion at `D₂`
(`hcca`: every key of `MustAgree(D₂) ∩ C°` is one `Ab` holds `L_out`'s own
location at, which that corollary gives under the three conditions at `D₂`'s
input). -/
theorem coneStrong_agree {Ab A₁''' A₁ : AEnv} {N₁ : LocSet} {lout : Loc} {K : Set Pos}
    (h : ConeStrong DD Θ Ab A₁''' A₁ N₁ lout)
    (hcca : ConeInv DD Θ lout Ab A₁ N₁ → ∀ q ∈ K, q ∈ coneIn DD Θ lout.pos → AObs DD Θ Ab q (.loc ⟨lout.atom, q⟩)) :
    ∀ q ∈ K, ObsEq DD Θ A₁''' A₁ q := by
  intro q hq
  by_contra hne
  have hinv := h.2 ⟨q, hne⟩
  rcases h.1 q with h' | ⟨hC, hl⟩
  · exact hne h'
  · have hAb := hcca hinv q hq hC
    have h₁ : AObs DD Θ A₁ q (.loc ⟨lout.atom, q⟩) := (hinv.2.2 q hC.1 _).2 hAb
    apply hne
    intro o
    constructor
    · intro ho; rw [AObs.functional ho hl]; exact h₁
    · intro ho; rw [AObs.functional ho h₁]; exact hl

/-- D-App's own package meets the strengthened clause. `A` is T-App's input
(and output) allocation environment, which is `Ab`; the exhibited environment is
`apA A lout F`; `N` is T-App's input pending-location set, its output `N ∖ F_out`. -/
theorem coneStrong_ap {A : AEnv} {N : LocSet} {lout : Loc} {τro τ : Ty} {F : Path → Option Atom}
    (hR : Θ lout.pos.region = some τro) (hτ : TypeAt DD τro lout.pos.path τ)
    (hF : A lout.pos.region = some (.started F)) (hA : AObs DD Θ A lout.pos (.loc lout))
    (hothers : ∀ π'', PathOf DD τ π'' → π'' ≠ [] → ∀ l ∈ N,
      l.pos = lout.pos.extend π'' → l = ⟨lout.atom, lout.pos.extend π''⟩) :
    ConeStrong DD Θ A (apA DD Θ A lout F) A (N \ outFam DD lout τ) lout := by
  refine ⟨fun q => ?_, fun _ => ⟨fun l hl hlC => ?_, fun hl => ?_, fun q _ o => Iff.rfl⟩⟩
  · by_cases hq : q ∈ outPos DD lout τ
    · by_cases he : q = lout.pos
      · subst he
        refine Or.inl fun o => ?_
        rw [obs_apA (DD := DD) (lout := lout) hR hτ hF lout.pos o]
        constructor
        · rintro (⟨-, rfl⟩ | ⟨h, -⟩)
          · exact hA
          · exact absurd hq h
        · intro ho
          rw [AObs.functional ho hA]
          exact Or.inl ⟨hq, rfl⟩
      · refine Or.inr ⟨⟨?_, he⟩, (obs_apA (DD := DD) (lout := lout) hR hτ hF q _).2 (Or.inl ⟨hq, rfl⟩)⟩
        obtain ⟨π, hπ, rfl⟩ := hq
        exact ⟨rfl, τro, τ, π, hR, hτ, hπ, rfl⟩
    · refine Or.inl fun o => ?_
      rw [obs_apA (DD := DD) (lout := lout) hR hτ hF q o]
      constructor
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact absurd h hq
        · exact h
      · intro h; exact Or.inr ⟨hq, h⟩
  · -- no member of the output pending-location set in `C°`
    obtain ⟨hlN, hlF⟩ := hl
    obtain ⟨⟨hreg, τR', τp, π, hR', hτp, hπ, hp⟩, hne⟩ := hlC
    rw [hR] at hR'; cases hR'
    obtain rfl := TypeAt.functional hτp hτ
    have hpos : l.pos = lout.pos.extend π := by
      simp only [Pos.extend]; rw [← hreg, ← hp]
    have hπne : π ≠ [] := by
      rintro rfl; apply hne; rw [hpos]; simp [Pos.extend]
    have := hothers π hπ hπne l hlN hpos
    exact hlF (mem_outFam.2 ⟨by rw [this], π, hπ, by rw [this]⟩)
  · exact hl.2 (mem_outFam.2 ⟨rfl, [], .nil _, by simp [Pos.extend]⟩)

/-! ### The cone clause, with lr's exemption

The clause must hold at every case whose `A'''` is not literally `A_oρ`.
Two are: D-App's (`A₁'`, which observes as `apA`, handled by
`coneStrong_ap`), and D-LetRegion's where `R` does not occur in `e`
(`A_o ∖ R`). There `A_oρ` moves `A_o`'s key `R` to `R_f`, so `A_oρ` observes
`φ` at `R_f`'s positions and `A_o ∖ R` observes nothing (`lr_cone_remove`).
The clause of def:reduct-package (`ReductPackageAt`, item 10) exempts
exactly that: a position in the region D-LetRegion freshens, where `A'''`
observes nothing. `ConeEx` is that clause, with `fresh` the exempt regions and
`lout?` the call output, if any. -/

/-- The clause as adopted. -/
def ConeEx (DD : Decls) (Θ : Theta) (Ab A''' Ao : AEnv) (No : LocSet) (fresh : List Region)
    (lout? : Option Loc) : Prop :=
  (∀ q, ObsEq DD Θ A''' Ao q ∨ (q.region ∈ fresh ∧ ∀ o, ¬ AObs DD Θ A''' q o) ∨
    ∃ lout, lout? = some lout ∧ q ∈ coneIn DD Θ lout.pos ∧ AObs DD Θ A''' q (.loc ⟨lout.atom, q⟩)) ∧
  (∀ lout, lout? = some lout → (∃ q ∈ coneIn DD Θ lout.pos, ¬ ObsEq DD Θ A''' Ao q) →
    ConeInv DD Θ lout Ab Ao No)

/-- The adopted clause is inductive through le's transport of `D₂`, as
`ConeStrong` is: the exemption is carried at an unwritten position by the
output formula, and a written position agrees. The call's facts are asked only
where there is a call. -/
theorem coneEx_step {Ab : AEnv} {fresh : List Region} {lout? : Option Loc}
    (hcall : ∀ lout, lout? = some lout → AObs DD Θ Ab lout.pos (.loc lout) ∧
      ∃ τR τo, Θ lout.pos.region = some τR ∧ TypeAt DD τR lout.pos.path τo)
    {J : Judg} (D₂ : HasType DD FD Θ J) (hcc : D₂.ClauseComplete)
    (hfree : ∀ lout, lout? = some lout → FreeAtom (DNode.e _ J D₂) lout.atom)
    {A₁''' A''' : AEnv} (hout : TOut (DD := DD) (Θ := Θ) J.A J.A' A₁''' A''' (tracesW D₂.traces))
    (hin : ConeEx DD Θ Ab A₁''' J.A J.N fresh lout?) : ConeEx DD Θ Ab A''' J.A' J.N' fresh lout? := by
  obtain ⟨t, ht⟩ := D₂.traces_nonempty hcc
  have unw : ∀ q, q ∉ tracesW D₂.traces → (∀ o, AObs DD Θ J.A q o ↔ AObs DD Θ J.A' q o) := by
    intro q hq
    exact fun o => (D₂.obs_unchanged t ht q (fun blk hb o hw => hq ⟨t, ht, blk, hb, o, hw⟩) o).symm
  refine ⟨fun q => ?_, fun lout hl ⟨q, hqC, hq⟩ => ?_⟩
  · by_cases hq : q ∈ tracesW D₂.traces
    · exact Or.inl (hout.1 q hq)
    · have hunch := unw q hq
      rcases hin.1 q with h | ⟨hf, hno⟩ | ⟨lout, hl, hC, hlo⟩
      · exact Or.inl fun o => (hout.2.1 q hq o).trans ((h o).trans (hunch o))
      · exact Or.inr (Or.inl ⟨hf, fun o h => hno o ((hout.2.1 q hq o).1 h)⟩)
      · exact Or.inr (Or.inr ⟨lout, hl, hC, (hout.2.1 q hq _).2 hlo⟩)
  · have hqW : q ∉ tracesW D₂.traces := fun h => hq (hout.1 q h)
    have hunch := unw q hqW
    have hq₁ : ¬ ObsEq DD Θ A₁''' J.A q := fun h =>
      hq fun o => (hout.2.1 q hqW o).trans ((h o).trans (hunch o))
    have hinv := hin.2 lout hl ⟨q, hqC, hq₁⟩
    obtain ⟨hAb, τR, τo, hR, hτ⟩ := hcall lout hl
    have hnone : ∀ q' ∈ descKeys DD Θ lout.pos, q' ∉ tracesW D₂.traces :=
      fun q' h₁ h₂ => hqW (cone_W hAb hR hτ D₂ hcc (hfree lout hl) hinv q' h₁ h₂ hqC.1)
    exact cone_out D₂ hcc (hfree lout hl) hinv hnone

/-- What the adopted clause gives le's reconciliation: agreement at every key of
a set `K` (`MustAgree(D₂)`) off the exempt regions, given
cor:call-cone-agreement's conclusion at `D₂`. -/
theorem coneEx_agree {Ab A₁''' A₁ : AEnv} {N₁ : LocSet} {fresh : List Region} {lout? : Option Loc}
    {K : Set Pos} (h : ConeEx DD Θ Ab A₁''' A₁ N₁ fresh lout?)
    (hK : ∀ q ∈ K, q.region ∉ fresh)
    (hcca : ∀ lout, lout? = some lout → ConeInv DD Θ lout Ab A₁ N₁ →
      ∀ q ∈ K, q ∈ coneIn DD Θ lout.pos → AObs DD Θ Ab q (.loc ⟨lout.atom, q⟩)) :
    ∀ q ∈ K, ObsEq DD Θ A₁''' A₁ q := by
  intro q hq
  by_contra hne
  rcases h.1 q with h' | ⟨hf, -⟩ | ⟨lout, hl, hC, hlo⟩
  · exact hne h'
  · exact hK q hq hf
  · have hinv := h.2 lout hl ⟨q, hC, hne⟩
    have hAb := hcca lout hl hinv q hq hC
    have h₁ : AObs DD Θ A₁ q (.loc ⟨lout.atom, q⟩) := (hinv.2.2 q hC.1 _).2 hAb
    apply hne
    intro o
    constructor
    · intro ho; rw [AObs.functional ho hlo]; exact h₁
    · intro ho; rw [AObs.functional ho h₁]; exact hlo

end SoCal
