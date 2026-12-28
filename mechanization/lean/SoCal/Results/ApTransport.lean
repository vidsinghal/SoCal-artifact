/-
lem:preservation-ap, *Transport* (lem:transport at the actual allocation
environment, with its restriction (5)): the carried body derivation, at the output family's
own allocation environment and pending-location set `F`, is carried to `A''`
(the caller's `A` with the output family written) and to `N ∪ F`, ending at
`N − F`. Agreement, avoidance, the region keys and `Δ_N = N − F`'s restrictions
(1), (3), (4) and (5) are discharged from T-App's premises; the transported
output observes what `A''` does.
-/
import SoCal.Results.TransportCensus

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- `F`, a call's output family: `L_out` at every path of the result type. -/
def outFam (DD : Decls) (lout : Loc) (τ : Ty) : LocSet :=
  {l | l.atom = lout.atom ∧ ∃ π, PathOf DD τ π ∧ l.pos = lout.pos.extend π}

/-- The output family's positions. -/
def outPos (DD : Decls) (lout : Loc) (τ : Ty) : Set Pos :=
  {q | ∃ π, PathOf DD τ π ∧ q = lout.pos.extend π}

/-- `A''` of lem:preservation-ap: `A` with `L_out` written at the output family's
positions, a descendant-set update at `ρ_out`. -/
noncomputable def apA (DD : Decls) (Θ : Theta) (A : AEnv) (lout : Loc) (F : Path → Option Atom) : AEnv :=
  A.set lout.pos.region (.started (famDescUpdate DD Θ F lout.pos.region lout.pos.path lout.atom))

section
variable {lout : Loc} {τ τro : Ty}

theorem mem_outFam {l : Loc} : l ∈ outFam DD lout τ ↔ l.atom = lout.atom ∧ l.pos ∈ outPos DD lout τ := by
  simp only [outFam, outPos, Set.mem_setOf_eq]

theorem outPos_region {q : Pos} (h : q ∈ outPos DD lout τ) : q.region = lout.pos.region := by
  obtain ⟨π, -, rfl⟩ := h; rfl

theorem inDesc_out_iff (hR : Θ lout.pos.region = some τro) (hτ : TypeAt DD τro lout.pos.path τ) {π' : Path} :
    InDesc DD Θ lout.pos.region lout.pos.path π' ↔ ∃ π, PathOf DD τ π ∧ π' = lout.pos.path ++ π := by
  constructor
  · rintro ⟨τR, τp, πc, hΘ, hT, hP, e⟩
    rw [hR] at hΘ; cases hΘ
    obtain rfl := TypeAt.functional hτ hT
    exact ⟨πc, hP, e⟩
  · rintro ⟨π, hP, e⟩
    exact ⟨τro, τ, π, hR, hτ, hP, e⟩

theorem mem_outPos_iff (hR : Θ lout.pos.region = some τro) (hτ : TypeAt DD τro lout.pos.path τ) {q : Pos} :
    q ∈ outPos DD lout τ ↔ q.region = lout.pos.region ∧ InDesc DD Θ lout.pos.region lout.pos.path q.path := by
  rw [inDesc_out_iff hR hτ]
  constructor
  · rintro ⟨π, hP, rfl⟩; exact ⟨rfl, π, hP, rfl⟩
  · rintro ⟨hr, π, hP, hp⟩
    refine ⟨π, hP, ?_⟩
    obtain ⟨r, pp⟩ := q; simp only at hr hp; subst hr hp; rfl

theorem outPos_closed (hR : Θ lout.pos.region = some τro) (hτ : TypeAt DD τro lout.pos.path τ) :
    ∀ ρ ∈ outPos DD lout τ, ∀ π', InDesc DD Θ ρ.region ρ.path π' →
      (⟨ρ.region, π'⟩ : Pos) ∈ outPos DD lout τ := by
  rintro ρ ⟨π, hP, rfl⟩ π' ⟨τR, τp, πc, hΘ, hT, hPc, e⟩
  simp only [Pos.extend] at hΘ hT e
  rw [hR] at hΘ; cases hΘ
  have hT' := (TypeAt.append hτ π τp).1 hT
  refine ⟨π ++ πc, PathOf.append hT' hPc, ?_⟩
  simp [Pos.extend, e]

theorem regPath_out (hR : Θ lout.pos.region = some τro) (hτ : TypeAt DD τro lout.pos.path τ) {π : Path}
    (h : PathOf DD τ π) : RegPath DD Θ lout.pos.region (lout.pos.path ++ π) :=
  ⟨τro, hR, PathOf.append hτ h⟩

/-- What `A''` observes: `L_out` at the output family's positions, `A`'s
observation elsewhere. -/
theorem obs_apA (hR : Θ lout.pos.region = some τro) (hτ : TypeAt DD τro lout.pos.path τ)
    {A : AEnv} {F : Path → Option Atom} (hF : A lout.pos.region = some (.started F)) (q : Pos) (o : Obs) :
    AObs DD Θ (apA DD Θ A lout F) q o ↔
      (q ∈ outPos DD lout τ ∧ o = .loc ⟨lout.atom, q⟩) ∨ (q ∉ outPos DD lout τ ∧ AObs DD Θ A q o) := by
  rw [mem_outPos_iff hR hτ]
  by_cases hr : q.region = lout.pos.region
  · unfold apA
    rw [AObs.set_started_iff hr o]
    have hA : AObs DD Θ A q o ↔ RegPath DD Θ lout.pos.region q.path ∧ ∃ L, F q.path = some L ∧ o = .loc ⟨L, q⟩ := by
      constructor
      · rintro ⟨hrp, ⟨h, -⟩ | ⟨F', L, hF', hL, e⟩⟩
        · rw [hr, hF] at h; cases h
        · rw [hr, hF] at hF'; cases hF'; exact ⟨hr ▸ hrp, L, hL, e⟩
      · rintro ⟨hrp, L, hL, e⟩; exact ⟨hr ▸ hrp, Or.inr ⟨F, L, hr ▸ hF, hL, e⟩⟩
    rw [hA]
    by_cases hd : InDesc DD Θ lout.pos.region lout.pos.path q.path
    · have hrp : RegPath DD Θ lout.pos.region q.path := by
        obtain ⟨π, hP, e⟩ := (inDesc_out_iff hR hτ).1 hd
        rw [e]; exact regPath_out hR hτ hP
      simp only [famDescUpdate, hd, if_true, Option.some.injEq, exists_eq_left', hr, true_and, not_true_eq_false,
        false_and, or_false]
      exact ⟨fun h => h.2, fun h => ⟨hrp, h⟩⟩
    · simp only [famDescUpdate, hd, if_false, hr, true_and, false_and, false_or, not_false_eq_true]
  · have hq : ¬ (q.region = lout.pos.region ∧ InDesc DD Θ lout.pos.region lout.pos.path q.path) :=
      fun h => hr h.1
    simp only [hq, false_and, false_or, not_false_eq_true, true_and]
    unfold apA
    constructor
    · rintro ⟨hrp, h⟩; simp only [AEnv.set, Function.update_of_ne hr] at h; exact ⟨hrp, h⟩
    · rintro ⟨hrp, h⟩; refine ⟨hrp, ?_⟩; simp only [AEnv.set, Function.update_of_ne hr]; exact h

end

/-- lem:transport at lem:preservation-ap, with its restriction (5). `Ds` is the carried body
derivation at the output family's allocation environment `Aₛ` (observing
`L_out` exactly at the family's positions, and ending where it started) and
pending-location set `F`; `A` is the caller's, of its sort, observing `L_out`
at `ρ_out`; `N` holds, beneath `ρ_out`, only `F`'s members (T-App's
sole-occupancy premise) and stands at typed positions; `Ds`'s term binds no
region and no atom of `N` or of `A`'s observations. -/
theorem ap_transport (hwf : WfDecl DD) {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {lout : Loc} {τ τro : Ty} {F : Path → Option Atom}
    (hR : Θ lout.pos.region = some τro) (hτ : TypeAt DD τro lout.pos.path τ)
    (hF : A lout.pos.region = some (.started F)) (hwfA : AEnv.WF DD Θ A)
    (hothers : ∀ π'', PathOf DD τ π'' → π'' ≠ [] → ∀ l ∈ N,
      l.pos = lout.pos.extend π'' → l = ⟨lout.atom, lout.pos.extend π''⟩)
    (hNty : ∀ l ∈ N, RegPath DD Θ l.pos.region l.pos.path)
    {Aₛ Aₛ' : AEnv} {U' : LocSet} {e : Expr} {t : LTy}
    (Ds : HasType DD FD Θ ⟨Γ, Sg, C, Aₛ, outFam DD lout τ, U, Aₛ', ∅, U', e, t⟩) (hcc : Ds.ClauseComplete)
    (hAs : ∀ q o, AObs DD Θ Aₛ q o ↔ q ∈ outPos DD lout τ ∧ o = .loc ⟨lout.atom, q⟩)
    (hAs' : ∀ q o, AObs DD Θ Aₛ' q o ↔ AObs DD Θ Aₛ q o)
    (hbN : ∀ l ∈ N, l.atom ∉ e.atomBinders.map Prod.fst)
    (hbA : ∀ q l, AObs DD Θ A q (.loc l) → l.atom ∉ e.atomBinders.map Prod.fst)
    (hrb : e.regionBinders = []) :
    ∃ (A₁' : AEnv) (D' : HasType DD FD Θ ⟨Γ, Sg, C, apA DD Θ A lout F, N ∪ outFam DD lout τ, U, A₁',
        N \ outFam DD lout τ, U', e, t⟩),
      D'.ClauseComplete ∧ (∀ q o, AObs DD Θ A₁' q o ↔ AObs DD Θ (apA DD Θ A lout F) q o) ∧
      ∀ R, (A₁' R).isSome ↔ (apA DD Θ A lout F R).isSome ∨ ((Aₛ' R).isSome ∧ Aₛ R = none) := by
  set A'' := apA DD Θ A lout F with hA''
  set X := N \ outFam DD lout τ with hX
  have hobs := obs_apA (DD := DD) (Θ := Θ) hR hτ hF
  -- at the family's positions `A''` and `Aₛ` observe the same
  have hsame : ∀ q ∈ outPos DD lout τ, ∀ o, AObs DD Θ A'' q o ↔ AObs DD Θ Aₛ q o := by
    intro q hq o
    rw [hobs, hAs]
    constructor
    · rintro (h | ⟨h, -⟩); exacts [h, absurd hq h]
    · intro h; exact Or.inl h
  have hwfA'' : AEnv.WF DD Θ A'' := hwfA.descUpdate hF _ _
  -- a member of `N` strictly beneath `ρ_out` is `F`'s
  have hbelow : ∀ x ∈ X, ¬ StrictBelow x.pos lout.pos := by
    rintro x ⟨hxN, hxF⟩ ⟨hr, π'', hne, hp⟩
    obtain ⟨τR', hΘ, hPx⟩ := hNty x hxN
    rw [hr, hR] at hΘ; cases hΘ
    rw [hp] at hPx
    obtain ⟨τ₀, hT₀, hP₀⟩ := PathOf.split hPx
    obtain rfl := TypeAt.functional hτ hT₀
    have hpos : x.pos = lout.pos.extend π'' := by
      rw [show x.pos = ⟨x.pos.region, x.pos.path⟩ from rfl, hr, hp]; rfl
    have := hothers π'' hP₀ hne x hxN hpos
    exact hxF (this ▸ ⟨rfl, π'', hP₀, rfl⟩)
  have hbelowF : ∀ q ∈ outPos DD lout τ, ∀ x ∈ X, ¬ StrictBelow x.pos q := by
    rintro q ⟨π, -, rfl⟩ x hx hs
    exact hbelow x hx hs.of_extend
  -- the census's invariant at `Ds`'s inputs
  have hI : CensusInv (DD := DD) (Θ := Θ) X Aₛ (outFam DD lout τ) := by
    refine ⟨fun x hx => hx.2, fun q l h => ?_, fun l hl x hx => ?_, fun q l h x hx => ?_, fun R h x hx => ?_⟩
    · obtain ⟨hq, he⟩ := (hAs q _).1 h
      cases he
      exact fun hx => hx.2 (mem_outFam.2 ⟨rfl, hq⟩)
    · exact hbelowF l.pos (mem_outFam.1 hl).2 x hx
    · exact hbelowF q ((hAs q _).1 h).1 x hx
    · obtain ⟨-, he⟩ := (hAs _ _).1 h; cases he
  have hΔa : DAvoid X e.atomBinders e.regionBinders := fun x hx =>
    ⟨hbN x hx.1, by rw [hrb]; simp⟩
  have hcen := (Ds.census X hcc hΔa hI).1
  -- lem:transport
  have hag : ∀ q ∈ Ds.mustAgree, ∃ o, AObs DD Θ Aₛ q o ∧ AObs DD Θ A'' q o := by
    intro q hq
    obtain ⟨o, ho⟩ := Ds.mustAgree_defined hwf hcc q hq
    exact ⟨o, ho, (hsame q ((hAs q o).1 ho).1 o).2 ho⟩
  have hav : TAvoidEntries (DD := DD) (Θ := Θ) Aₛ A'' e.atomBinders e.regionBinders := by
    intro q o h₁ h₂
    rcases (hobs q o).1 h₁ with ⟨hq, he⟩ | ⟨hq, h⟩
    · exact absurd ((hAs q o).2 ⟨hq, he⟩) h₂
    · refine ⟨by rw [hrb]; simp, fun l hl => ?_⟩
      subst hl; exact hbA q l h
  have hkey : ∀ R, (A'' R).isSome → Aₛ R = none → R ∉ e.boundRegions := fun R _ _ => by
    simp [Expr.boundRegions, hrb]
  obtain ⟨A₁', D', hcc', hout⟩ := lem_transport hwf Ds hcc A'' hwfA'' hag hav hkey X
    (fun l hl => (hcen l hl).1) (fun l hl => (hcen l hl).2.1)
    (fun l hl => ⟨by simpa [Expr.boundAtoms] using hbN l hl.1, by simp [Expr.boundRegions, hrb]⟩)
    (fun l hl => (hcen l hl).2.2)
  -- `Ds` writes only at the family's positions
  have hW : tracesW Ds.traces ⊆ outPos DD lout τ :=
    (Ds.writes_in (outPos DD lout τ) (outPos_closed hR hτ) hcc hrb
      (fun q l h => ((hAs q _).1 h).1) (fun R h => by obtain ⟨-, he⟩ := (hAs _ _).1 h; cases he)).1
  have hNe : outFam DD lout τ ∪ X = N ∪ outFam DD lout τ := by
    ext l; simp only [hX, Set.mem_union, Set.mem_sdiff]; tauto
  have hNe' : (∅ : LocSet) ∪ X = N \ outFam DD lout τ := by simp [hX]
  refine ⟨A₁', HasType.cast (by rw [hNe, hNe']) D', ?_, fun q o => ?_, hout.2.2⟩
  · have e' : ∀ {J J' : Judg} (h : J = J') (D : HasType DD FD Θ J), D.ClauseComplete →
        (HasType.cast h D).ClauseComplete := fun h D hD => by subst h; exact hD
    exact e' _ D' hcc'
  · by_cases hq : q ∈ tracesW Ds.traces
    · rw [hout.1 q hq o, hAs' q o, hsame q (hW hq) o]
    · exact hout.2.1 q hq o

end SoCal
