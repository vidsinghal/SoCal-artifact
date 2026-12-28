/-
Cursor facts read off store well-formedness: lem:call-safety,
lem:field-projection.
-/
import SoCal.Results.DerivStructure

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- `MGet` returns the resolution where there is one (under `M`'s sort,
resolution being single-valued). -/
theorem MGet_eq {M : MEnv} (hM : MEnv.WF DD Θ M) {l : Loc} {c : Cursor} (h : MRes DD Θ M l c) :
    MGet DD Θ M l = c := by
  have hex : ∃ c, MRes DD Θ M l c := ⟨c, h⟩
  simp only [MGet, hex, dif_pos]
  exact MRes.functional hM (Classical.choose_spec hex) h

/-- Along a sequence of `advanceField` links at keys other than `κ`, realized
in `M` (clause 2), the projection at `κ` is carried unchanged. -/
theorem chain_proj_preserved {S : Store} {C : CEnv} {M : MEnv} (hM : MEnv.WF DD Θ M)
    (hcr : CReal DD Θ S C M) {ρ : Pos} {K : Con} {j : ℕ} (ls : ℕ → Atom) (k : ℕ)
    (hlinks : ∀ i, 1 ≤ i → i ≤ k → ∃ ki t, ki ≠ j ∧
      C ⟨ls i, ρ⟩ = some (.advField ⟨ls (i - 1), ρ⟩ K ki t))
    {c₀ cκ : Cursor} (h₀ : MRes DD Θ M ⟨ls 0, ρ⟩ c₀) (hκ : c₀.proj [⟨K, j⟩] = some cκ) :
    ∀ i, i ≤ k → ∃ ci, MRes DD Θ M ⟨ls i, ρ⟩ ci ∧ ci.proj [⟨K, j⟩] = some cκ := by
  intro i
  induction i with
  | zero => intro _; exact ⟨c₀, h₀, hκ⟩
  | succ i ih =>
    intro hi
    obtain ⟨ci, hci, hpi⟩ := ih (by omega)
    obtain ⟨ki, t, hkj, hC⟩ := hlinks (i + 1) (by omega) hi
    obtain ⟨⟨ci', hci'⟩, -, -, -, -, hfield⟩ := hcr _ _ hC
    obtain ⟨cK, g, -, -, hrep⟩ := (hfield _ _ _ _ rfl).2 ci' ci hci' (by simpa using hci)
    refine ⟨ci', hci', ?_⟩
    rw [hrep, Cursor.proj_replace_ne _ _ (by simp only [ne_eq, Key.mk.injEq, true_and]; exact hkj.symm)]
    exact hpi

/-- lem:field-projection's equation wherever both sides are defined: every
resolution of `E` projects at `(K, j)` to every resolution of `L_x^{R.π}`.
`lem_field_projection` is the lemma, with the definedness hypotheses. -/
theorem field_projection_eq {S : Store} (_hS : WriteOnce S) {C : CEnv} {A : AEnv} {N : LocSet}
    {M : MEnv} (hM : MEnv.WF DD Θ M) (hcr : CReal DD Θ S C M) {ρ₀ : Pos} {K : Con} {j : ℕ}
    {E : Loc} (_hE : AObs DD Θ A ρ₀ (.loc E)) {Lx : Atom} (_hroot : ChainRoot C E ⟨Lx, ρ₀⟩)
    (hseq : ∃ (k : ℕ) (ls : ℕ → Atom), ls 0 = Lx ∧ ls k = E.atom ∧
      ∀ i, 1 ≤ i → i ≤ k → ∃ ki t, ki < j ∧
        C ⟨ls i, ρ₀⟩ = some (.advField ⟨ls (i - 1), ρ₀⟩ K ki t))
    (_hN : (⟨Lx, ρ₀.child ⟨K, j⟩⟩ : Loc) ∈ N) (hEpos : E.pos = ρ₀) :
    ∀ cE cx, MRes DD Θ M E cE → MRes DD Θ M ⟨Lx, ρ₀.child ⟨K, j⟩⟩ cx →
      cE.proj [⟨K, j⟩] = some cx := by
  intro cE cx hcE hcx
  obtain ⟨k, ls, hls0, hlsk, hlinks⟩ := hseq
  -- `M` resolves `L_x` at `ρ₀`: it is `E` itself, or the first link's argument
  have hx₀ : ∃ c₀, MRes DD Θ M ⟨Lx, ρ₀⟩ c₀ := by
    cases k with
    | zero =>
      rw [hls0] at hlsk
      refine ⟨cE, ?_⟩
      have : E = ⟨Lx, ρ₀⟩ := by cases E; simp_all
      rw [← this]; exact hcE
    | succ k =>
      obtain ⟨k₁, t, -, hC⟩ := hlinks 1 le_rfl (by omega)
      obtain ⟨-, hpred, -⟩ := hcr _ _ hC
      have := hpred ⟨ls 0, ρ₀⟩ rfl
      rw [hls0] at this
      exact this
  obtain ⟨c₀, hc₀⟩ := hx₀
  have hκ : c₀.proj [⟨K, j⟩] = some cx := MRes.proj_of_extend hM hc₀ (π' := [⟨K, j⟩]) hcx
  have hpres := chain_proj_preserved hM hcr ls k
    (fun i h1 h2 => by
      obtain ⟨ki, t, hlt, hC⟩ := hlinks i h1 h2
      exact ⟨ki, t, by omega, hC⟩) (hls0 ▸ hc₀) hκ k le_rfl
  obtain ⟨ck, hck, hpk⟩ := hpres
  have hE : (⟨ls k, ρ₀⟩ : Loc) = E := by cases E; simp_all
  rw [hE] at hck
  obtain rfl := MRes.functional hM hck hcE
  exact hpk

/-- lem:field-projection (Cursor projection at a pending field). With clause
2, `π = π₀.(K, j)`, `E = A(R.π₀)`, `L_x^{R.π₀} = root_C(E)`
and `L_x^{R.π} ∈ N`, where every entry the chain root's witnessing sequence
passes through (from `E` back to `L_x`) carries an `advanceField` form for `K`
at a field index strictly below `j`, and with `M` defined at `E` and at
`L_x^{R.π}`: `M(E)↓(K, j)` is defined and equals `M(L_x^{R.π})`. (`M` is a
location map of the grammar's sort.) -/
theorem lem_field_projection {S : Store} (hS : WriteOnce S) {C : CEnv} {A : AEnv} {N : LocSet}
    {M : MEnv} (hM : MEnv.WF DD Θ M) (hcr : CReal DD Θ S C M) {ρ₀ : Pos} {K : Con} {j : ℕ}
    {E : Loc} (hE : AObs DD Θ A ρ₀ (.loc E)) {Lx : Atom} (hroot : ChainRoot C E ⟨Lx, ρ₀⟩)
    (hseq : ∃ (k : ℕ) (ls : ℕ → Atom), ls 0 = Lx ∧ ls k = E.atom ∧
      ∀ i, 1 ≤ i → i ≤ k → ∃ ki t, ki < j ∧
        C ⟨ls i, ρ₀⟩ = some (.advField ⟨ls (i - 1), ρ₀⟩ K ki t))
    (hN : (⟨Lx, ρ₀.child ⟨K, j⟩⟩ : Loc) ∈ N) (hEpos : E.pos = ρ₀)
    (hdE : MDef DD Θ M E) (hdx : MDef DD Θ M ⟨Lx, ρ₀.child ⟨K, j⟩⟩) :
    ∃ cE cx, MRes DD Θ M E cE ∧ MRes DD Θ M ⟨Lx, ρ₀.child ⟨K, j⟩⟩ cx ∧
      cE.proj [⟨K, j⟩] = some cx := by
  obtain ⟨cE, hcE⟩ := hdE
  obtain ⟨cx, hcx⟩ := hdx
  exact ⟨cE, cx, hcE, hcx, field_projection_eq hS hM hcr hE hroot hseq hN hEpos cE cx hcE hcx⟩

/-- A resolved cursor is a layout cursor of the type its position holds (`M`'s
cursors are typed at their keys' positions, and projection keeps the type). -/
theorem MRes.isCursor {M : MEnv} (hM : MEnv.WF DD Θ M) {l : Loc} {c : Cursor}
    (h : MRes DD Θ M l c) {τR τ : Ty} (hR : Θ l.pos.region = some τR)
    (hτ : TypeAt DD τR l.pos.path τ) : IsCursor DD τ c := by
  obtain ⟨π₀, π₁, τR', τ₀, c₀, hc₀, hp, hR', h₀, h₁, hc⟩ := h
  rw [hR] at hR'
  cases hR'
  obtain ⟨τR₂, τk, hR₂, hτk, hcur⟩ := hM.2.1 _ c₀ hc₀
  simp only at hR₂ hτk
  rw [hR] at hR₂
  cases hR₂
  have e₀ := hτk.functional h₀
  subst e₀
  rw [hp] at hτ
  have hτ₁ := (h₀.append π₁ τ).1 hτ
  obtain ⟨c', hc', hcur'⟩ := hcur.proj hτ₁
  rw [hc] at hc'
  cases hc'
  exact hcur'

theorem MGet_spec {M : MEnv} {l : Loc} (h : MDef DD Θ M l) : MRes DD Θ M l (MGet DD Θ M l) := by
  have h' : ∃ c, MRes DD Θ M l c := h
  unfold MGet
  rw [dif_pos h']
  exact Classical.choose_spec h'

/-- lem:call-safety (Call-output cursor safety at the root path). Under
`⊢data`, the write-log condition and store well-formedness (with allocation
well-formedness, its clause 3), let a T-App instance's premises stand at these
components: `L_out^{ρ_out} ∈ N`; `A(ρ_out) = L_out^{ρ_out}`;
`τ = typeAt(τ_{R_out}, π_out)`; `L_out^{ρ_out} ∉ fieldLinks(C)`; below it, no
field link and no predecessor; below it, no other pending member. Then `M`
resolves `L_out^{ρ_out}`, every `i_π` exists, and both the written-index bound
and pending-location separation hold at `π = ε`. (`M` a location map of the
grammar's sort.) -/
theorem lem_call_safety (_hwf : WfDecl DD) {S : Store} {M : MEnv} (hM : MEnv.WF DD Θ M)
    (_hlog : WriteLog (AllocPos DD Θ M) S) {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    (hswf : StoreWF DD Θ Sg C A N U M S) {lout : Loc} {τR τ : Ty}
    (h1 : lout ∈ N) (h2 : AObs DD Θ A lout.pos (.loc lout))
    (h3 : Θ lout.pos.region = some τR ∧ TypeAt DD τR lout.pos.path τ)
    (h4 : ¬ InFieldLinks C lout)
    (_h5 : ∀ πc, PathOf DD τ πc → πc ≠ [] →
      ¬ InFieldLinks C ⟨lout.atom, lout.pos.extend πc⟩ ∧ ¬ InSources C ⟨lout.atom, lout.pos.extend πc⟩)
    (_h6 : ∀ π, PathOf DD τ π → π ≠ [] → ∀ l ∈ N, l.pos = lout.pos.extend π →
      l = ⟨lout.atom, lout.pos.extend π⟩) :
    MDef DD Θ M lout ∧ (∀ π, PathOf DD τ π → ∃ c, (MGet DD Θ M lout).proj π = some c) ∧
    WrittenIndexBound DD Θ S M lout [] ∧ PendingSeparation DD Θ M N lout [] := by
  -- item 2 of allocation well-formedness at `ρ_out`
  have hpos : lout.pos ∈ AEnv.positions DD Θ A := by
    obtain ⟨hrp, hA | ⟨F, L, hF, -, -⟩⟩ := h2
    · exact absurd hA.2 (by simp)
    · exact ⟨by rw [hF]; rfl, hrp⟩
  obtain ⟨hdef, -, hmark⟩ := hswf.allocation.2 lout.pos hpos lout h2
  have hres := MGet_spec hdef
  refine ⟨hdef, ?_, ?_, ?_⟩
  · intro π hπ
    have hcur := MRes.isCursor hM hres h3.1 h3.2
    obtain ⟨τ', hτ'⟩ := hπ.typeAt
    obtain ⟨c, hc, -⟩ := hcur.proj hτ'
    exact ⟨c, hc⟩
  · have := hmark h1 _ hres
    simp only [WrittenIndexBound, Cursor.ix, Cursor.rootAt, Cursor.proj_nil, Option.map_some,
      Option.getD_some, Pos.extend, List.append_nil]
    exact this
  · intro lx hlx hpx hne hdx
    have hpx' : lx.pos = lout.pos := by simpa [Pos.extend] using hpx
    have hne' : lx ≠ lout := by simpa [Pos.extend] using hne
    simp only [Cursor.ix, Cursor.rootAt, Cursor.proj_nil, Option.map_some, Option.getD_some]
    by_contra hge
    push Not at hge
    have hlx' : lx = ⟨lx.atom, lout.pos⟩ := by rw [← hpx']
    -- entry-max: the member's index is at most the entry's
    have hmax := hswf.entryMax lout.pos lout h2 lx.atom (hlx' ▸ hlx) (hlx' ▸ hdx)
    rw [← hlx'] at hmax
    have heq : (MGet DD Θ M lx).idx = (MGet DD Θ M lout).idx := le_antisymm hmax hge
    -- chains, first conjunct: an advanceField chain joins them
    have hlout : lout = ⟨lout.atom, lout.pos⟩ := rfl
    obtain ⟨ls, ⟨hls_ne, hlinks⟩, hends⟩ := (hswf.chains.1 lx.atom lout.atom lout.pos
      (hlx' ▸ hlx) (hlout ▸ h1) (hlx' ▸ hdx) (hlout ▸ hdef)).1 (by rw [← hlx', ← hlout]; exact heq)
    have hmemo : some lout.atom ∈ ({ls.head?, ls.getLast?} : Set (Option Atom)) := by
      rw [hends]; simp
    have hmemx : some lx.atom ∈ ({ls.head?, ls.getLast?} : Set (Option Atom)) := by
      rw [hends]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmemo hmemx
    by_cases hlen : ls.length ≤ 1
    · -- one entry: the two ends are one atom, so the member is the output
      obtain ⟨a, rfl⟩ : ∃ a, ls = [a] := by
        rcases ls with _ | ⟨a, _ | ⟨b, t⟩⟩
        · exact absurd rfl hls_ne
        · exact ⟨a, rfl⟩
        · simp at hlen
      simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq, or_self] at hmemo hmemx
      apply hne'
      rw [hlx', hmemx, ← hmemo]
    · push Not at hlen
      rcases hmemo with ho | ho
      · -- the output is the chain's first entry: it is some link's predecessor
        have hl := hlinks 0 (by omega)
        obtain ⟨K, k, t, hC⟩ := hl
        have h0 : ls[0] = lout.atom := by
          rw [List.head?_eq_getElem?] at ho
          exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans ho.symm)
        rw [h0] at hC
        exact hswf.chains.2.2 lout.pos lout h2 h1 ⟨_, _, hC, rfl⟩
      · -- the output is the chain's last entry: it is a field link
        have hl := hlinks (ls.length - 2) (by omega)
        obtain ⟨K, k, t, hC⟩ := hl
        have hlast : ls[ls.length - 2 + 1] = lout.atom := by
          rw [List.getLast?_eq_getElem?] at ho
          have : ls.length - 2 + 1 = ls.length - 1 := by omega
          simp only [this]
          exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans ho.symm)
        rw [hlast] at hC
        exact h4 ⟨_, hC, trivial⟩

/-- lem:call-safety-b (Pending-location separation at call-output
descendants). Under lem:call-safety's hypotheses, pending-location separation
holds at every non-empty `π ∈ paths(τ)`: premise 6 leaves no member of `N` at
`ρ_out.π` but `L_out^{ρ_out.π}`, which the property exempts. Only premise 6 is
read. -/
theorem lem_call_safety_b (_hwf : WfDecl DD) {S : Store} {M : MEnv} (_hM : MEnv.WF DD Θ M)
    (_hlog : WriteLog (AllocPos DD Θ M) S) {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    (_hswf : StoreWF DD Θ Sg C A N U M S) {lout : Loc} {τR τ : Ty}
    (_h1 : lout ∈ N) (_h2 : AObs DD Θ A lout.pos (.loc lout))
    (_h3 : Θ lout.pos.region = some τR ∧ TypeAt DD τR lout.pos.path τ)
    (_h4 : ¬ InFieldLinks C lout)
    (_h5 : ∀ πc, PathOf DD τ πc → πc ≠ [] →
      ¬ InFieldLinks C ⟨lout.atom, lout.pos.extend πc⟩ ∧ ¬ InSources C ⟨lout.atom, lout.pos.extend πc⟩)
    (h6 : ∀ π, PathOf DD τ π → π ≠ [] → ∀ l ∈ N, l.pos = lout.pos.extend π →
      l = ⟨lout.atom, lout.pos.extend π⟩) :
    ∀ π, PathOf DD τ π → π ≠ [] → PendingSeparation DD Θ M N lout π :=
  fun π hπ hne lx hlx hpos hneq _ => absurd (h6 π hπ hne lx hlx hpos) hneq

end SoCal
