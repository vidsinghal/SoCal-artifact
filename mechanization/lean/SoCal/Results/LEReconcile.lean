/-
lem:preservation-le, *Reconciling the allocation environments*: lem:transport
of the carried `D₂` from `A₁ρ` to the restored first-premise output
`A₁'''^{+Q'}`, at `Δ_N = ∅`.

Agreement at `MustAgree`: the input `A₁ρ` observes something there
(`mustAgree_defined`). At a region of `Q'` both sides hold `φ`. Elsewhere the
inner package's cone clause gives observation-equality: its D-LetRegion
exemption is refused (no `MustAgree` position stands at the freshened
region), and its call cone is settled by cor:call-cone-agreement.
Avoidance of the entries also comes from the cone clause: where `A₁'''` and
`A₁ρ` observe differently, the position is in the call cone, observing the
call's output atom, and both that atom and that region occur in `e₁`. The
region-key half is `le_continuation_hkey_assembled`.
-/
import SoCal.Results.LEPackage
import SoCal.Results.LESubject
import SoCal.Results.ConeClause
import SoCal.Results.RestoreQ

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### Observations read one key -/

theorem AObs.congr_region {A A' : AEnv} {q : Pos} (h : A q.region = A' q.region) (o : Obs) :
    AObs DD Θ A q o ↔ AObs DD Θ A' q o := by
  simp only [AObs, h]

theorem AEnv.restoreSet_mem {A : AEnv} {Q : Finset Region} {R : Region} (h : R ∈ Q) :
    A.restoreSet Q R = some .unstarted := by simp [AEnv.restoreSet, h]

/-! ### The renamings and the removed keys -/

/-- A step renaming commutes with removing keys it does not move. -/
theorem Renaming.aenv_removeSet_eq (ρ : Renaming) {A : AEnv} {Q : Finset Region} {R' : Region} (hR' : R' ∉ Q)
    (hsrc : ∀ R Rf, ρ = .region R Rf → R ∉ Q ∧ ∀ r, (A r).isSome → r ≠ Rf) :
    ρ.aenv (A.removeSet Q) R' = ρ.aenv A R' := by
  cases ρ with
  | id => simp [Renaming.aenv, AEnv.removeSet, hR']
  | atom L Lf => simp [Renaming.aenv, AtomRen.aenv, AEnv.removeSet, hR']
  | region R Rf =>
    obtain ⟨hRQ, hA⟩ := hsrc R Rf rfl
    have hA' : ∀ r, (A.removeSet Q r).isSome → r ≠ Rf := fun r h => hA r (by
      simp only [AEnv.removeSet] at h; split_ifs at h; exacts [absurd h (by simp), h])
    simp only [Renaming.aenv]
    apply Option.ext
    intro s
    rw [RegRen.aenv_eq_some hA', RegRen.aenv_eq_some hA]
    constructor
    · rintro ⟨r, h, he⟩
      simp only [AEnv.removeSet] at h
      split_ifs at h; exact ⟨r, h, he⟩
    · rintro ⟨r, h, he⟩
      refine ⟨r, ?_, he⟩
      have hr : r ∉ Q := by
        intro hq
        by_cases hrR : r = R
        · exact hRQ (hrR ▸ hq)
        · simp only [Region.rename, hrR, if_false] at he; exact hR' (he ▸ hq)
      simp [AEnv.removeSet, hr, h]

/-- The region D-LetRegion freshens, read through the renaming: a position
whose region is not the renamed-from one stands at the freshened region after
renaming only if it did before. -/
theorem BStep.pos_lrFresh {whole : Expr} {S : Store} {M : MEnv} {r : Expr} {Θ' : Theta} {S' : Store}
    {M' : MEnv} {r' : Expr} (B : BStep DD FD whole Θ S M r Θ' S' M' r') {q : Pos}
    (hR : ∀ R Rf, B.renaming = .region R Rf → q.region ≠ R) (hq : (B.renaming.pos q).region ∈ B.lrFresh) :
    q.region ∈ B.freshRegions := by
  cases B with
  | letRegion R₀ τ e Rf hf =>
    have := hR R₀ Rf rfl
    simp only [BStep.renaming, Renaming.pos, RegRen.pos, Region.rename, this, if_false, BStep.lrFresh] at hq
    simpa [BStep.freshRegions] using hq
  | _ => simp [BStep.lrFresh] at hq

/-! ### The cone clause of the reduct package

The package's cone clause exempts the region D-LetRegion reveals outright: there
`A_oρ` has no key (the redex's output was masked) and the exhibited environment
observes the body's own output. `ConeExR` is that clause (`ConeEx` of
Results/ConeClause with the exemption's "observes nothing" dropped). -/

/-- The cone clause of the reduct package. -/
def ConeExR (DD : Decls) (Θ : Theta) (Ab A₃ Ao : AEnv) (No : LocSet) (fresh : List Region)
    (lout? : Option Loc) : Prop :=
  (∀ q, ObsEq DD Θ A₃ Ao q ∨ q.region ∈ fresh ∨
    ∃ lout, lout? = some lout ∧ q ∈ coneIn DD Θ lout.pos ∧ AObs DD Θ A₃ q (.loc ⟨lout.atom, q⟩)) ∧
  (∀ lout, lout? = some lout → (∃ q ∈ coneIn DD Θ lout.pos, ¬ ObsEq DD Θ A₃ Ao q) →
    ConeInv DD Θ lout Ab Ao No)

/-- The clause is inductive through le's transport of `D₂` (as `coneEx_step`). -/
theorem coneExR_step {Ab : AEnv} {fresh : List Region} {lout? : Option Loc}
    (hcall : ∀ lout, lout? = some lout → AObs DD Θ Ab lout.pos (.loc lout) ∧
      ∃ τR τo, Θ lout.pos.region = some τR ∧ TypeAt DD τR lout.pos.path τo)
    {J : Judg} (D₂ : HasType DD FD Θ J) (hcc : D₂.ClauseComplete)
    (hfree : ∀ lout, lout? = some lout → FreeAtom (DNode.e _ J D₂) lout.atom)
    {A₁₃ A₃ : AEnv} (hout : TOut (DD := DD) (Θ := Θ) J.A J.A' A₁₃ A₃ (tracesW D₂.traces))
    (hin : ConeExR DD Θ Ab A₁₃ J.A J.N fresh lout?) : ConeExR DD Θ Ab A₃ J.A' J.N' fresh lout? := by
  obtain ⟨t, ht⟩ := D₂.traces_nonempty hcc
  have unw : ∀ q, q ∉ tracesW D₂.traces → (∀ o, AObs DD Θ J.A q o ↔ AObs DD Θ J.A' q o) := by
    intro q hq
    exact fun o => (D₂.obs_unchanged t ht q (fun blk hb o hw => hq ⟨t, ht, blk, hb, o, hw⟩) o).symm
  refine ⟨fun q => ?_, fun lout hl ⟨q, hqC, hq⟩ => ?_⟩
  · by_cases hq : q ∈ tracesW D₂.traces
    · exact Or.inl (hout.1 q hq)
    · have hunch := unw q hq
      rcases hin.1 q with h | hf | ⟨lout, hl, hC, hlo⟩
      · exact Or.inl fun o => (hout.2.1 q hq o).trans ((h o).trans (hunch o))
      · exact Or.inr (Or.inl hf)
      · exact Or.inr (Or.inr ⟨lout, hl, hC, (hout.2.1 q hq _).2 hlo⟩)
  · have hqW : q ∉ tracesW D₂.traces := fun h => hq (hout.1 q h)
    have hunch := unw q hqW
    have hq₁ : ¬ ObsEq DD Θ A₁₃ J.A q := fun h =>
      hq fun o => (hout.2.1 q hqW o).trans ((h o).trans (hunch o))
    have hinv := hin.2 lout hl ⟨q, hqC, hq₁⟩
    obtain ⟨hAb, τR, τo, hR, hτ⟩ := hcall lout hl
    have hnone : ∀ q' ∈ descKeys DD Θ lout.pos, q' ∉ tracesW D₂.traces :=
      fun q' h₁ h₂ => hqW (cone_W hAb hR hτ D₂ hcc (hfree lout hl) hinv q' h₁ h₂ hqC.1)
    exact cone_out D₂ hcc (hfree lout hl) hinv hnone

/-- Agreement at every key of `K` off the exempt regions (as `coneEx_agree`). -/
theorem coneExR_agree {Ab A₁₃ A₁ : AEnv} {N₁ : LocSet} {fresh : List Region} {lout? : Option Loc}
    {K : Set Pos} (h : ConeExR DD Θ Ab A₁₃ A₁ N₁ fresh lout?)
    (hK : ∀ q ∈ K, q.region ∉ fresh)
    (hcca : ∀ lout, lout? = some lout → ConeInv DD Θ lout Ab A₁ N₁ →
      ∀ q ∈ K, q ∈ coneIn DD Θ lout.pos → AObs DD Θ Ab q (.loc ⟨lout.atom, q⟩)) :
    ∀ q ∈ K, ObsEq DD Θ A₁₃ A₁ q := by
  intro q hq
  by_contra hne
  rcases h.1 q with h' | hf | ⟨lout, hl, hC, hlo⟩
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

/-! ### The transport -/

/-- lem:preservation-le's reconciling step. `D₂c` is the carried
continuation, at `A₁ρ`; `A₁'''` the inner package's exhibited output, whose
cone clause (`hcone`) is read against `ρ(A₁ ∖ Q')`; `Q'` the restored keys,
holding `φ` in `A₁ρ`.
The cone clause is the package's (`ConeExR`: at
the region D-LetRegion reveals the exhibited environment may observe the body's
output, where `A₁ρ` has no key), and the entries it observes there avoid `e₂`'s
binders (`hfav`: that region is fresh for the whole term and those atoms
are locally provided at `e₁`, package item rp:local). -/
theorem le_reconcile (hwf : WfDecl DD) {Θ'' : Theta} {whole : Expr} {S : Store} {M : MEnv} {r : Expr}
    {S'' : Store} {M'' : MEnv} {r' : Expr} (B : BStep DD FD whole Θ S M r Θ'' S'' M'' r')
    {Γ' : TEnv} {Sg' : LocSet} {C' : CEnv} {A₁ : AEnv} {N₁ U₁ : LocSet} {Ao : AEnv} {No Uo : LocSet}
    {e₂ : Expr} {t : LTy}
    (D₂c : HasType DD FD Θ'' ⟨Γ', Sg', C', B.renaming.aenv A₁, N₁, U₁, Ao, No, Uo, e₂, t⟩)
    (hcc : D₂c.ClauseComplete) (Q : Finset Region) {Ab A₁''' : AEnv}
    (hcone : ConeExR DD Θ'' Ab A₁''' (B.renaming.aenv (A₁.removeSet Q)) N₁ B.lrFresh B.callOut)
    (hcca : ∀ lout, B.callOut = some lout → ConeInv DD Θ'' lout Ab (B.renaming.aenv (A₁.removeSet Q)) N₁ →
      ∀ q ∈ D₂c.mustAgree, q ∈ coneIn DD Θ'' lout.pos → AObs DD Θ'' Ab q (.loc ⟨lout.atom, q⟩))
    (hQ : ∀ R ∈ Q, B.renaming.aenv A₁ R = some .unstarted)
    (hrm : ∀ R' ∉ Q, B.renaming.aenv (A₁.removeSet Q) R' = B.renaming.aenv A₁ R')
    (hfr : ∀ q ∈ D₂c.mustAgree, q.region ∉ B.lrFresh)
    (hout : ∀ lout, B.callOut = some lout → lout.atom ∉ e₂.boundAtoms ∧ lout.pos.region ∉ e₂.boundRegions)
    (hkey : ∀ R, ((A₁'''.restoreSet Q) R).isSome → B.renaming.aenv A₁ R = none → R ∉ e₂.boundRegions)
    (hfav : ∀ q o, q.region ∈ B.lrFresh → AObs DD Θ'' A₁''' q o →
      q.region ∉ e₂.boundRegions ∧ ∀ l : Loc, o = .loc l → l.atom ∉ e₂.boundAtoms)
    (hwfA : AEnv.WF DD Θ'' (A₁'''.restoreSet Q)) :
    ∃ (A''' : AEnv) (D₂t : HasType DD FD Θ'' ⟨Γ', Sg', C', A₁'''.restoreSet Q, N₁, U₁, A''', No, Uo, e₂, t⟩),
      D₂t.ClauseComplete ∧
      TOut (DD := DD) (Θ := Θ'') (B.renaming.aenv A₁) Ao (A₁'''.restoreSet Q) A''' (tracesW D₂c.traces) := by
  -- observation-equality with `ρ(A₁ ∖ Q')` on `MustAgree`
  have hobs : ∀ q ∈ D₂c.mustAgree, ObsEq DD Θ'' A₁''' (B.renaming.aenv (A₁.removeSet Q)) q :=
    coneExR_agree hcone hfr hcca
  -- at a position off `Q'`, `ρ(A₁ ∖ Q')`, `ρA₁`, and `A₁'''` against its restoration
  have off : ∀ q : Pos, q.region ∉ Q → ∀ o,
      (AObs DD Θ'' (B.renaming.aenv (A₁.removeSet Q)) q o ↔ AObs DD Θ'' (B.renaming.aenv A₁) q o) ∧
      (AObs DD Θ'' (A₁'''.restoreSet Q) q o ↔ AObs DD Θ'' A₁''' q o) := by
    intro q hq o
    exact ⟨AObs.congr_region (hrm _ hq) o, AObs.congr_region (AEnv.restoreSet_ne hq) o⟩
  have on : ∀ q : Pos, q.region ∈ Q → ∀ o,
      AObs DD Θ'' (A₁'''.restoreSet Q) q o ↔ AObs DD Θ'' (B.renaming.aenv A₁) q o := by
    intro q hq o
    exact AObs.congr_region (by rw [AEnv.restoreSet_mem hq, hQ _ hq]) o
  have hag : ∀ q ∈ D₂c.mustAgree, ∃ o, AObs DD Θ'' (B.renaming.aenv A₁) q o ∧
      AObs DD Θ'' (A₁'''.restoreSet Q) q o := by
    intro q hq
    obtain ⟨o, ho⟩ := D₂c.mustAgree_defined hwf hcc q hq
    refine ⟨o, ho, ?_⟩
    by_cases hqQ : q.region ∈ Q
    · exact (on q hqQ o).2 ho
    · exact (off q hqQ o).2.2 ((hobs q hq o).2 ((off q hqQ o).1.2 ho))
  have hav : TAvoidEntries (DD := DD) (Θ := Θ'') (B.renaming.aenv A₁) (A₁'''.restoreSet Q)
      e₂.atomBinders e₂.regionBinders := by
    intro q o h₁ h₂
    by_cases hqQ : q.region ∈ Q
    · exact absurd ((on q hqQ o).1 h₁) h₂
    · have h₁' := (off q hqQ o).2.1 h₁
      rcases hcone.1 q with h | hf | ⟨lout, hl, hC, hlo⟩
      · exact absurd ((off q hqQ o).1.1 ((h o).1 h₁')) h₂
      · exact hfav q o hf h₁'
      · obtain rfl := AObs.functional h₁' hlo
        obtain ⟨ha, hr⟩ := hout lout hl
        have hqr : q.region = lout.pos.region := by
          have := hC.1
          simp only [descKeys, Set.mem_setOf_eq] at this
          exact this.1
        refine ⟨by rw [hqr]; exact hr, fun l hl' => ?_⟩
        cases hl'
        exact ha
  obtain ⟨A''', D₂t, hcc', hTO⟩ := lem_transport hwf D₂c hcc _ hwfA hag hav hkey ∅
    (by simp) (by simp) (by simp) (by simp)
  have hN : N₁ ∪ (∅ : LocSet) = N₁ := Set.union_empty _
  have hNo : No ∪ (∅ : LocSet) = No := Set.union_empty _
  refine ⟨A''', HasType.cast (by rw [hN, hNo]) D₂t, HasType.cast_cc _ D₂t hcc', hTO⟩

end SoCal
