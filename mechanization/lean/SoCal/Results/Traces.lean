/-
Allocation-environment traces: the observation of `A` under the five
operations, lem:write-fixed, lem:trace-last-write, lem:silent-clause.
-/
import SoCal.Results.ReadAddress

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### Observations under the operations writing `A` -/

theorem AObs.functional {A : AEnv} {q : Pos} {o₁ o₂ : Obs} (h₁ : AObs DD Θ A q o₁)
    (h₂ : AObs DD Θ A q o₂) : o₁ = o₂ := by
  obtain ⟨-, ⟨hA, rfl⟩ | ⟨F, L, hF, hL, rfl⟩⟩ := h₁ <;>
    obtain ⟨-, ⟨hA', rfl⟩ | ⟨F', L', hF', hL', rfl⟩⟩ := h₂
  · rfl
  · rw [hA] at hF'; cases hF'
  · rw [hF] at hA'; cases hA'
  · rw [hF] at hF'; cases hF'; rw [hL] at hL'; cases hL'; rfl

/-- An update at another region leaves an observation alone. -/
theorem AObs.update_ne {A : AEnv} {R : Region} {v : Option AState} {q : Pos} (h : q.region ≠ R)
    (o : Obs) : AObs DD Θ (Function.update A R v) q o ↔ AObs DD Θ A q o := by
  simp only [AObs, Function.update_of_ne h]

/-- An observation reads `Θ` at its own region only: updating `Θ` at another
region leaves it alone. -/
theorem AObs.theta_update_ne {A : AEnv} {R : Region} {τ : Ty} {q : Pos} (h : q.region ≠ R)
    (o : Obs) : AObs DD (Function.update Θ R (some τ)) A q o ↔ AObs DD Θ A q o := by
  simp only [AObs, RegPath, Function.update_of_ne h]

/-- An observation reads `Θ` at its own region only. -/
theorem AObs.theta_congr {Θ' : Theta} {A : AEnv} {q : Pos} (h : Θ q.region = Θ' q.region) (o : Obs) :
    AObs DD Θ A q o ↔ AObs DD Θ' A q o := by
  simp only [AObs, RegPath, h]

/-- An observation read at `Θ` is read alike at any extension of `Θ`. -/
theorem AObs.theta_ext_eq {Θ' : Theta} {A : AEnv} {q : Pos} {o : Obs} (h : AObs DD Θ A q o)
    (e : Theta.Ext Θ Θ') : Θ q.region = Θ' q.region := by
  obtain ⟨⟨τ, hτ, -⟩, -⟩ := h
  rw [hτ, e _ _ hτ]

/-- Nothing is observed at a region the allocation environment has no key for. -/
theorem AObs.not_of_none {A : AEnv} {q : Pos} (h : A q.region = none) (o : Obs) :
    ¬ AObs DD Θ A q o := by
  rintro ⟨-, ⟨hA, -⟩ | ⟨F, L, hA, -⟩⟩ <;> simp [h] at hA

/-- Erasing a region's events leaves the events at every other region. -/
theorem mem_traceErase_getElem {R : Region} {t : List (Set AEvent)} {i : ℕ}
    (hi : i < (traceErase R t).length) {ev : AEvent} :
    ev ∈ (traceErase R t)[i] ↔ ev ∈ t[i]'(by simpa [traceErase] using hi) ∧ ev.key.region ≠ R := by
  simp [traceErase]

/-- An observation reads the allocation environment at its own region only. -/
theorem aobs_congr_A {A A' : AEnv} {q : Pos} (h : A q.region = A' q.region) (o : Obs) :
    AObs DD Θ A q o ↔ AObs DD Θ A' q o := by
  simp only [AObs, h]

/-- An update at a region to a family agreeing at `q.path` leaves the
observation at `q` alone. -/
theorem AObs.set_same {A : AEnv} {R : Region} {F F' : Path → Option Atom} (hA : A R = some (.started F))
    {q : Pos} (hq : q.region = R) (hF : F' q.path = F q.path) (o : Obs) :
    AObs DD Θ (A.set R (.started F')) q o ↔ AObs DD Θ A q o := by
  subst hq
  simp only [AObs, AEnv.set, Function.update_self, hA]
  constructor
  · rintro ⟨hrp, ⟨h, -⟩ | ⟨G, L, hG, hL, rfl⟩⟩
    · cases h
    · cases hG; exact ⟨hrp, Or.inr ⟨F, L, rfl, hF ▸ hL, rfl⟩⟩
  · rintro ⟨hrp, ⟨h, -⟩ | ⟨G, L, hG, hL, rfl⟩⟩
    · cases h
    · cases hG; exact ⟨hrp, Or.inr ⟨F', L, rfl, hF.trans hL, rfl⟩⟩

/-- The observation a family installs at a position of its region. -/
theorem AObs.set_started {A : AEnv} {R : Region} {F : Path → Option Atom} {π : Path} {L : Atom}
    (hrp : RegPath DD Θ R π) (hF : F π = some L) :
    AObs DD Θ (A.set R (.started F)) ⟨R, π⟩ (.loc ⟨L, ⟨R, π⟩⟩) :=
  ⟨hrp, Or.inr ⟨F, L, by simp [AEnv.set], hF, rfl⟩⟩

/-- The observation at a position of a region set to a family reads that
family alone. -/
theorem AObs.set_started_iff {A : AEnv} {R : Region} {G : Path → Option Atom} {q : Pos}
    (hq : q.region = R) (o : Obs) :
    AObs DD Θ (A.set R (.started G)) q o ↔
      RegPath DD Θ R q.path ∧ ∃ L, G q.path = some L ∧ o = .loc ⟨L, q⟩ := by
  subst hq
  simp only [AObs, AEnv.set, Function.update_self]
  constructor
  · rintro ⟨hrp, ⟨h, -⟩ | ⟨G', L, hG, hL, rfl⟩⟩
    · cases h
    · cases hG; exact ⟨hrp, L, hL, rfl⟩
  · rintro ⟨hrp, L, hL, rfl⟩
    exact ⟨hrp, Or.inr ⟨G, L, rfl, hL, rfl⟩⟩

theorem InDesc.regPath {R : Region} {π q : Path} (h : InDesc DD Θ R π q) : RegPath DD Θ R q := by
  obtain ⟨τR, τp, πc, hR, hτ, hπc, rfl⟩ := h
  exact ⟨τR, hR, PathOf.append hτ hπc⟩

/-! ### lem:write-fixed -/


/-- lem:write-fixed (A rule's allocation-environment update fixes its written
values). Two instances of a prefix rule or of T-DataConstructor sharing every
metavariable but `A`, each satisfying the rule's own premises, conclude with
the same observation at every key of `OwnWrite(ρ)`: stated at each rule's
where-clause operation, with the rule's own premises on `A` as hypotheses. -/
theorem lem_write_fixed :
    -- T-LetRegion: region insertion installs `φ` on the whole family
    (∀ (A A₁ : AEnv) (R : Region), ∀ q ∈ famKeys DD Θ R, ∀ o,
      AObs DD Θ (A.insertUnstarted R) q o ↔ AObs DD Θ (A₁.insertUnstarted R) q o) ∧
    -- T-LetLoc-Start: both inputs unstarted at `R`; the start installs `F_L`
    (∀ (A A₁ : AEnv) (R : Region) (L : Atom), A R = some .unstarted → A₁ R = some .unstarted →
      ∀ q ∈ famKeys DD Θ R, ∀ o, AObs DD Θ (A.start DD Θ R L) q o ↔ AObs DD Θ (A₁.start DD Θ R L) q o) ∧
    -- T-LetLoc-Advance-Field: a point update at `R.π`
    (∀ (A A₁ : AEnv) (ρ : Pos) (F F₁ : Path → Option Atom) (L : Atom),
      A ρ.region = some (.started F) → A₁ ρ.region = some (.started F₁) → ∀ o,
      AObs DD Θ (A.set ρ.region (.started (famUpdate F ρ.path L))) ρ o ↔
        AObs DD Θ (A₁.set ρ.region (.started (famUpdate F₁ ρ.path L))) ρ o) ∧
    -- T-LetLoc-Advance-Tags, T-LetLoc-After, T-DataConstructor: a descendant-set update
    (∀ (A A₁ : AEnv) (ρ : Pos) (F F₁ : Path → Option Atom) (L : Atom),
      A ρ.region = some (.started F) → A₁ ρ.region = some (.started F₁) →
      ∀ q ∈ descKeys DD Θ ρ, ∀ o,
      AObs DD Θ (A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L))) q o ↔
        AObs DD Θ (A₁.set ρ.region (.started (famDescUpdate DD Θ F₁ ρ.region ρ.path L))) q o) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro A A₁ R q ⟨hq, -⟩ o
    subst hq
    simp [AObs, AEnv.insertUnstarted]
  · rintro A A₁ R L - - q ⟨hq, -⟩ o
    subst hq
    simp [AObs, AEnv.start]
  · intro A A₁ ρ F F₁ L _ _ o
    simp [AObs, AEnv.set, famUpdate]
  · rintro A A₁ ρ F F₁ L _ _ q ⟨hq, hd⟩ o
    rw [AObs.set_started_iff hq, AObs.set_started_iff hq]
    have e₁ : famDescUpdate DD Θ F ρ.region ρ.path L q.path = some L := by simp [famDescUpdate, hd]
    have e₂ : famDescUpdate DD Θ F₁ ρ.region ρ.path L q.path = some L := by simp [famDescUpdate, hd]
    rw [e₁, e₂]

/-! ### The preliminary fact: a trace that does not write `q` leaves it -/

/-- A trace writes no `q`. -/
def AvoidsKey (t : List (Set AEvent)) (q : Pos) : Prop := ∀ blk ∈ t, ∀ o, AEvent.write q o ∉ blk

/-- If some trace of a derivation writes no `q`, the derivation's conclusion
observes at `q` exactly what its input does (lem:trace-last-write's
preliminary fact). -/
theorem HasType.obs_unchanged {J : Judg} (D : HasType DD FD Θ J) :
    ∀ t ∈ D.traces, ∀ q, AvoidsKey t q → ∀ o, AObs DD Θ J.A' q o ↔ AObs DD Θ J.A q o := by
  refine HasType.rec
    (motive_1 := fun Θ J D => ∀ t ∈ D.traces, ∀ q, AvoidsKey t q →
      ∀ o, AObs DD Θ J.A' q o ↔ AObs DD Θ J.A q o)
    (motive_2 := fun Θ J D => ∀ t ∈ D.traces, ∀ q, AvoidsKey t q →
      ∀ o, AObs DD Θ J.A' q o ↔ AObs DD Θ J.A q o)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar => intros; exact Iff.rfl
  case tLoc => intros; exact Iff.rfl
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ t ht q hq o
    obtain ⟨t₁, ht₁, t₂', ht₂, rfl⟩ := ht
    have h₁ := ih₁ t₁ ht₁ q (fun blk hb => hq blk (List.mem_append_left _ hb)) o
    have h₂ := ih₂ t₂' ht₂ q (fun blk hb => hq blk (List.mem_append_right _ hb)) o
    exact h₂.trans h₁
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp tr htr q hq o
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 htr
    exact ihp i tr hi q hq o
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih tr htr q hq o
    obtain ⟨t', ht', rfl⟩ := htr
    have hq' : q ∉ famKeys DD Θ R := by
      rintro ⟨hqR, hrp⟩
      apply hq (famWritesLoc (DD := DD) (Θ := Θ) R L) (by simp) (.loc ⟨L, q⟩)
      exact ⟨q.path, hqR ▸ hrp, by cases q; simp_all⟩
    refine (ih t' ht' q (fun blk hb => hq blk (by simp [hb])) o).trans ?_
    simp only
    by_cases hqR : q.region = R
    · -- a position of `R` off its family: undefined on both sides
      have hnrp : ¬ RegPath DD Θ R q.path := fun h => hq' ⟨hqR, h⟩
      constructor
      · rintro ⟨hrp, -⟩; exact absurd (hqR ▸ hrp) hnrp
      · rintro ⟨hrp, -⟩; exact absurd (hqR ▸ hrp) hnrp
    · exact AObs.update_ne hqR o
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih tr htr q hq o
    obtain ⟨t', ht', rfl⟩ := htr
    refine (ih t' ht' q (fun blk hb => hq blk (by simp [hb])) o).trans ?_
    simp only
    by_cases hqR : q.region = ρ.region
    · have hnd : ¬ InDesc DD Θ ρ.region ρ.path q.path := by
        intro hd
        apply hq (descWrites (DD := DD) (Θ := Θ) ρ L) (by simp) (.loc ⟨L, q⟩)
        exact ⟨q.path, hd, by cases q; simp_all⟩
      exact AObs.set_same hF hqR (by simp [famDescUpdate, hnd]) o
    · exact AObs.update_ne hqR o
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih tr htr q hq o
    obtain ⟨t', ht', rfl⟩ := htr
    refine (ih t' ht' q (fun blk hb => hq blk (by simp [hb])) o).trans ?_
    simp only
    by_cases hqR : q.region = ρ.region
    · have hne : q.path ≠ ρ.path := by
        intro he
        apply hq {.write ρ (.loc ⟨L, ρ⟩)} (by simp) (.loc ⟨L, ρ⟩)
        have : q = ρ := by cases q; cases ρ; simp_all
        rw [this]; rfl
      exact AObs.set_same hF hqR (by simp [famUpdate, Function.update_of_ne hne]) o
    · exact AObs.update_ne hqR o
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih tr htr q hq o
    obtain ⟨t', ht', rfl⟩ := htr
    refine (ih t' ht' q (fun blk hb => hq blk (by simp [hb])) o).trans ?_
    simp only
    by_cases hqR : q.region = ρ.region
    · have hnd : ¬ InDesc DD Θ ρ.region ρ.path q.path := by
        intro hd
        apply hq (descWrites (DD := DD) (Θ := Θ) ρ L) (by simp) (.loc ⟨L, q⟩)
        exact ⟨q.path, hd, by cases q; simp_all⟩
      exact AObs.set_same hF hqR (by simp [famDescUpdate, hnd]) o
    · exact AObs.update_ne hqR o
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink hNchain
      hbelow hAentry hUfac hUself hF Dfac Dself ihfac ihself tr htr q hq o
    have htr' : tr = [{.read ρ}, descWrites (DD := DD) (Θ := Θ) ρ L] := htr
    subst htr'
    by_cases hqR : q.region = ρ.region
    · have hnd : ¬ InDesc DD Θ ρ.region ρ.path q.path := by
        intro hd
        apply hq (descWrites (DD := DD) (Θ := Θ) ρ L) (by simp) (.loc ⟨L, q⟩)
        exact ⟨q.path, hd, by cases q; simp_all⟩
      exact AObs.set_same hF hqR (by simp [famDescUpdate, hnd]) o
    · exact AObs.update_ne hqR o
  case tApp => intros; exact Iff.rfl
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih tr htr q hq o
    obtain ⟨t', ht', rfl⟩ := htr
    simp only
    have hAR : A R = none := by
      have := hfresh.2.2.2.1; simp only [AEnv.regionsOcc, Set.mem_setOf_eq] at this
      exact Option.not_isSome_iff_eq_none.1 this
    by_cases hqR : q.region = R
    · -- `R` is out of scope on both sides: neither environment has the key
      have h₁ : (A''.remove R) q.region = none := by simp [AEnv.remove, hqR]
      have h₂ : A q.region = none := by rw [hqR]; exact hAR
      exact iff_of_false (AObs.not_of_none h₁ o) (AObs.not_of_none h₂ o)
    · -- the erasure keeps every event at `q`, so the body avoids `q`
      have hav : AvoidsKey t' q := by
        intro blk hb o' hw'
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
        apply hq _ (List.getElem_mem (l := traceErase R t') (n := k) (by simpa [traceErase] using hk)) o'
        exact (mem_traceErase_getElem _).2 ⟨hw', hqR⟩
      have h := ih t' ht' q hav o
      rw [AObs.theta_update_ne hqR, AObs.theta_update_ne hqR] at h
      refine (Iff.trans ?_ h).trans ?_
      · exact aobs_congr_A (by simp [AEnv.remove, Function.update_of_ne hqR]) o
      · exact aobs_congr_A (by simp [AEnv.insertUnstarted, Function.update_of_ne hqR]) o
  case tPat => intros; rename_i ih t ht q hq o; exact ih t ht q hq o

/-- The keys written on the erased traces: those written on the traces, off the
erased region. -/
theorem tracesW_erase (R : Region) (T : Set (List (Set AEvent))) :
    tracesW {t | ∃ t' ∈ T, t = traceErase R t'} = {q | q ∈ tracesW T ∧ q.region ≠ R} := by
  ext q
  constructor
  · rintro ⟨_, ⟨t', ht', rfl⟩, blk, hb, o, hw⟩
    simp only [traceErase, List.mem_map] at hb
    obtain ⟨b, hb, rfl⟩ := hb
    exact ⟨⟨t', ht', b, hb, o, hw.1⟩, hw.2⟩
  · rintro ⟨⟨t', ht', b, hb, o, hw⟩, hr⟩
    exact ⟨_, ⟨t', ht', rfl⟩, _, List.mem_map_of_mem hb, o, hw, hr⟩

/-! ### lem:trace-last-write -/

/-- The write block of a rule installs, at each key it writes, the value its
event carries. -/
theorem famWritesLoc_obs {A : AEnv} {R : Region} {L : Atom} {q : Pos} {o : Obs}
    (h : AEvent.write q o ∈ famWritesLoc (DD := DD) (Θ := Θ) R L) :
    AObs DD Θ (A.start DD Θ R L) q o := by
  obtain ⟨π, hrp, he⟩ := h
  simp only [AEvent.write.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  refine (AObs.set_started_iff rfl _).2 ⟨hrp, L, by simp [constFam, hrp], rfl⟩

theorem famWritesPhi_obs {A : AEnv} {R : Region} {q : Pos} {o : Obs}
    (h : AEvent.write q o ∈ famWritesPhi (DD := DD) (Θ := Θ) R) :
    AObs DD Θ (A.insertUnstarted R) q o := by
  obtain ⟨π, hrp, he⟩ := h
  simp only [AEvent.write.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨hrp, Or.inl ⟨by simp [AEnv.insertUnstarted], rfl⟩⟩

theorem descWrites_obs {A : AEnv} {ρ : Pos} {L : Atom} {F : Path → Option Atom} {q : Pos} {o : Obs}
    (h : AEvent.write q o ∈ descWrites (DD := DD) (Θ := Θ) ρ L) :
    AObs DD Θ (A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L))) q o := by
  obtain ⟨q', hd, he⟩ := h
  simp only [AEvent.write.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact (AObs.set_started_iff rfl _).2 ⟨hd.regPath, L, by simp [famDescUpdate, hd], rfl⟩

/-- lem:trace-last-write (The final allocation-environment write determines the
output entry). Under `⊢data`, for a clause-complete derivation, a trace `t` of
it, and `e` the last `write(q)` event on `t` (installing `o`): the
derivation's conclusion observes `o` at `q`. -/
theorem lem_trace_last_write (_hwf : WfDecl DD) {J : Judg} (D : HasType DD FD Θ J)
    (_hcc : D.ClauseComplete) :
    ∀ t ∈ D.traces, ∀ q o (i : ℕ) (hi : i < t.length), AEvent.write q o ∈ t[i] →
      (∀ j (hj : j < t.length), i < j → ∀ o', AEvent.write q o' ∉ t[j]) →
      AObs DD Θ J.A' q o := by
  refine HasType.rec
    (motive_1 := fun Θ J D => ∀ t ∈ D.traces, ∀ q o (i : ℕ) (hi : i < t.length),
      AEvent.write q o ∈ t[i] → (∀ j (hj : j < t.length), i < j → ∀ o', AEvent.write q o' ∉ t[j]) →
      AObs DD Θ J.A' q o)
    (motive_2 := fun Θ J D => ∀ t ∈ D.traces, ∀ q o (i : ℕ) (hi : i < t.length),
      AEvent.write q o ∈ t[i] → (∀ j (hj : j < t.length), i < j → ∀ o', AEvent.write q o' ∉ t[j]) →
      AObs DD Θ J.A' q o)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar =>
    intros; rename_i t ht q o i hi hw hlast
    have : t = [] := ht
    subst this; simp at hi
  case tLoc =>
    intros; rename_i t ht q o i hi hw hlast
    have : t = [] := ht
    subst this; simp at hi
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ t ht q o i hi hw hlast
    obtain ⟨t₁, ht₁, t₂', ht₂, rfl⟩ := ht
    by_cases hlt : i < t₁.length
    · rw [List.getElem_append_left hlt] at hw
      have h₁ := ih₁ t₁ ht₁ q o i hlt hw (fun j hj hij o' hw' => hlast j (by simp; omega) hij o'
        (by rw [List.getElem_append_left hj]; exact hw'))
      have hav : AvoidsKey t₂' q := by
        intro blk hb o' hw'
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
        exact hlast (t₁.length + k) (by simp; omega) (by omega) o'
          (by rw [List.getElem_append_right (by omega)]; simpa using hw')
      exact (D₂.obs_unchanged t₂' ht₂ q hav o).2 h₁
    · rw [List.getElem_append_right (by omega)] at hw
      exact ih₂ t₂' ht₂ q o (i - t₁.length) (by simp at hi; omega) hw (fun j hj hij o' hw' => hlast
        (t₁.length + j) (by simp; omega) (by omega) o'
        (by rw [List.getElem_append_right (by omega)]; simpa using hw'))
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp tr htr q o i hi hw hlast
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 htr
    exact ihp k tr hk q o i hi hw hlast
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih tr htr q o i hi hw hlast
    obtain ⟨t', ht', rfl⟩ := htr
    match i, hi, hw with
    | 0, _, hw => simp at hw
    | 1, _, hw =>
      have hav : AvoidsKey t' q := by
        intro blk hb o' hw'
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
        exact hlast (k + 2) (by simp; omega) (by omega) o' (by simpa using hw')
      exact (D.obs_unchanged t' ht' q hav o).2 (famWritesLoc_obs hw)
    | i + 2, hi, hw =>
      exact ih t' ht' q o i (by simp at hi; omega) (by simpa using hw) (fun j hj hij o' hw' =>
        hlast (j + 2) (by simp; omega) (by omega) o' (by simpa using hw'))
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih tr htr q o i hi hw hlast
    obtain ⟨t', ht', rfl⟩ := htr
    match i, hi, hw with
    | 0, _, hw => simp at hw
    | 1, _, hw =>
      have hav : AvoidsKey t' q := by
        intro blk hb o' hw'
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
        exact hlast (k + 2) (by simp; omega) (by omega) o' (by simpa using hw')
      exact (D.obs_unchanged t' ht' q hav o).2 (descWrites_obs hw)
    | i + 2, hi, hw =>
      exact ih t' ht' q o i (by simp at hi; omega) (by simpa using hw) (fun j hj hij o' hw' =>
        hlast (j + 2) (by simp; omega) (by omega) o' (by simpa using hw'))
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih tr htr q o i hi hw hlast
    obtain ⟨t', ht', rfl⟩ := htr
    match i, hi, hw with
    | 0, _, hw => simp at hw
    | 1, _, hw =>
      have hav : AvoidsKey t' q := by
        intro blk hb o' hw'
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
        exact hlast (k + 2) (by simp; omega) (by omega) o' (by simpa using hw')
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Set.mem_singleton_iff,
        AEvent.write.injEq] at hw
      obtain ⟨hq, ho⟩ := hw
      subst hq ho
      refine (D.obs_unchanged t' ht' q hav _).2 ?_
      exact (AObs.set_started_iff rfl _).2 ⟨hA.1, L, by simp [famUpdate], rfl⟩
    | i + 2, hi, hw =>
      exact ih t' ht' q o i (by simp at hi; omega) (by simpa using hw) (fun j hj hij o' hw' =>
        hlast (j + 2) (by simp; omega) (by omega) o' (by simpa using hw'))
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih tr htr q o i hi hw hlast
    obtain ⟨t', ht', rfl⟩ := htr
    match i, hi, hw with
    | 0, _, hw => simp at hw
    | 1, _, hw =>
      have hav : AvoidsKey t' q := by
        intro blk hb o' hw'
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
        exact hlast (k + 2) (by simp; omega) (by omega) o' (by simpa using hw')
      exact (D.obs_unchanged t' ht' q hav o).2 (descWrites_obs hw)
    | i + 2, hi, hw =>
      exact ih t' ht' q o i (by simp at hi; omega) (by simpa using hw) (fun j hj hij o' hw' =>
        hlast (j + 2) (by simp; omega) (by omega) o' (by simpa using hw'))
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink hNchain
      hbelow hAentry hUfac hUself hF Dfac Dself ihfac ihself tr htr q o i hi hw hlast
    have htr' : tr = [{.read ρ}, descWrites (DD := DD) (Θ := Θ) ρ L] := htr
    subst htr'
    match i, hi, hw with
    | 0, _, hw => simp at hw
    | 1, _, hw => exact descWrites_obs hw
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink hA
      hlinks hsrcs hothers Dargs ihargs tr htr q o i hi hw hlast
    have htr' : tr = [{.read lout.pos}] := htr
    subst htr'
    match i, hi, hw with
    | 0, _, hw => simp at hw
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih tr htr q o i hi hw hlast
    obtain ⟨t', ht', rfl⟩ := htr
    have hi' : i < t'.length := by simpa [traceErase] using hi
    obtain ⟨hw', hqR⟩ := (mem_traceErase_getElem hi).1 hw
    simp only [AEvent.key] at hqR
    have h := ih t' ht' q o i hi' hw' (fun j hj hij o' hw'' => hlast j (by simpa [traceErase] using hj)
      hij o' ((mem_traceErase_getElem _).2 ⟨hw'', hqR⟩))
    rw [AObs.theta_update_ne hqR] at h
    exact (aobs_congr_A (by simp [AEnv.remove, Function.update_of_ne hqR]) o).2 h
  case tPat => intros; rename_i ih t ht q o i hi hw hlast; exact ih t ht q o i hi hw hlast

/-- lem:trace-last-write at T-Pattern's clause judgment: the clause's traces are
its body's and its output `A'` is its body's. -/
theorem lem_trace_last_write_pat (hwf : WfDecl DD) {PJ : PJudg} (P : PatType DD FD Θ PJ)
    (hcc : P.ClauseComplete) :
    ∀ t ∈ P.traces, ∀ q o (i : ℕ) (hi : i < t.length), AEvent.write q o ∈ t[i] →
      (∀ j (hj : j < t.length), i < j → ∀ o', AEvent.write q o' ∉ t[j]) →
      AObs DD Θ PJ.A' q o := by
  cases P with
  | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D =>
    exact lem_trace_last_write hwf D hcc

/-! ### lem:silent-clause -/

/-- A clause-complete derivation has a trace. -/
theorem HasType.traces_nonempty {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) :
    D.traces.Nonempty := by
  refine HasType.rec
    (motive_1 := fun Θ J D => D.ClauseComplete → D.traces.Nonempty)
    (motive_2 := fun Θ J D => D.ClauseComplete → D.traces.Nonempty)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hcc
  case tVar => intros; exact ⟨[], rfl⟩
  case tLoc => intros; exact ⟨[], rfl⟩
  case tLet =>
    intro Θ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₁ D₂ ih₁ ih₂ hcc
    obtain ⟨t₁, h₁⟩ := ih₁ hcc.1
    obtain ⟨t₂, h₂⟩ := ih₂ hcc.2
    exact ⟨t₁ ++ t₂, t₁, h₁, t₂, h₂, rfl⟩
  case tCase =>
    intro Θ _ _ _ _ _ _ _ _ _ v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc
    have h0 : 0 < pats.length := List.length_pos_of_ne_nil hcc.1
    obtain ⟨tr, htr⟩ := ihp ⟨0, h0⟩ (hcc.2.2 ⟨0, h0⟩)
    exact ⟨tr, Set.mem_iUnion.2 ⟨⟨0, h0⟩, htr⟩⟩
  case tStart => intros; rename_i ih hcc; obtain ⟨t, ht⟩ := ih hcc; exact ⟨_, t, ht, rfl⟩
  case tAdvTags => intros; rename_i ih hcc; obtain ⟨t, ht⟩ := ih hcc; exact ⟨_, t, ht, rfl⟩
  case tAdvField => intros; rename_i ih hcc; obtain ⟨t, ht⟩ := ih hcc; exact ⟨_, t, ht, rfl⟩
  case tAfter => intros; rename_i ih hcc; obtain ⟨t, ht⟩ := ih hcc; exact ⟨_, t, ht, rfl⟩
  case tData => intros; exact ⟨_, rfl⟩
  case tApp => intros; exact ⟨_, rfl⟩
  case tRegion => intros; rename_i ih hcc; obtain ⟨t, ht⟩ := ih hcc; exact ⟨_, t, ht, rfl⟩
  case tPat => intros; rename_i ih hcc; exact ih hcc

/-- lem:silent-clause (A case clause that does not write a key preserves it).
At a T-Case node with shared input `A_J` and shared output `A_J'`, and clause
derivations each clause-complete: if some clause `D_κ` has `q ∉ W(D_κ)`, then
`A_J(q) = A_J'(q)`, both defined or both undefined together. -/
theorem lem_silent_clause {scrut : LTy} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} {A' : AEnv} {N' U' : LocSet} {pats : List Pat} {t : LTy}
    (Dpat : (i : Fin pats.length) →
      PatType DD FD Θ ⟨scrut, Γ, Sg, C, A, N, U, A', N', U', pats[i], t⟩)
    (hcc : ∀ i, (Dpat i).ClauseComplete) (κ : Fin pats.length) {q : Pos}
    (hq : q ∉ tracesW (Dpat κ).traces) : ∀ o, AObs DD Θ A q o ↔ AObs DD Θ A' q o := by
  intro o
  have key : ∀ {J : PJudg} (P : PatType DD FD Θ J), P.ClauseComplete →
      J.pat = pats[κ] → q ∉ tracesW P.traces → (AObs DD Θ J.A q o ↔ AObs DD Θ J.A' q o) := by
    intro J P hccP _ hqP
    cases P with
    | tPat τs'' ls _ _ _ _ _ _ _ _ _ K bs e t' τs hK hn hbind hfresh hLd hxd hres D =>
      obtain ⟨tr, htr⟩ := D.traces_nonempty hccP
      have hav : AvoidsKey tr q := fun blk hb o' hw => hqP ⟨tr, htr, blk, hb, o', hw⟩
      exact (D.obs_unchanged tr htr q hav o).symm
  exact key (Dpat κ) (hcc κ) rfl hq

end SoCal
