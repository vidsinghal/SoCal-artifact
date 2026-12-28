/-
lem:preservation-ap's *Transport* (Results/ApTransport) at a carried body that
binds regions.

`HasType.writes_inR` is `HasType.writes_in` (Results/TransportCensus) without
its hypothesis that the subject binds no region: under a `letregion` the body
writes the bound region's positions, which lie outside `dom Θ` and which the
T-LetRegion node erases from its traces. The induction reads each node
at its own `Θ'` (an extension of the root's), with the working set enlarged by
the positions outside the root's `dom Θ`; at the root the traces lie in
`dom Θ` (`HasType.traces_dom`), so they lie in `P`.

`ap_transportR` is `ap_transport` without `hrb : e.regionBinders = []`: every
region the carried term binds is outside `dom Θ`, while the pending locations,
the caller's allocation keys and observations and the transported positions
are inside it.
-/
import SoCal.Results.ApTransport
import SoCal.Results.SubstFreshRegion

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### Where a derivation that binds regions writes -/

/-- A set of positions closed under typed descent at `Θ`. -/
def DescClosed (DD : Decls) (Θ : Theta) (P : Set Pos) : Prop :=
  ∀ ρ ∈ P, ∀ π', InDesc DD Θ ρ.region ρ.path π' → (⟨ρ.region, π'⟩ : Pos) ∈ P

/-- Closure, read at an extension of `Θ`, of `P` enlarged by the positions
outside `dom Θ`. -/
theorem DescClosed.ext {P : Set Pos} (hP : DescClosed DD Θ P) {Θ' : Theta} (hext : Theta.Ext Θ Θ') :
    DescClosed DD Θ' (P ∪ {q | Θ q.region = none}) := by
  rintro ρ hρ π' hd
  cases hθ : Θ ρ.region with
  | none => exact Or.inr hθ
  | some τ =>
    rcases hρ with hρ | hρ
    · refine Or.inl (hP ρ hρ π' ?_)
      obtain ⟨τR, τp, πc, h₁, h₂, h₃, h₄⟩ := hd
      rw [hext _ _ hθ] at h₁; cases h₁
      exact ⟨τ, τp, πc, hθ, h₂, h₃, h₄⟩
    · exact absurd hθ (by rw [show Θ ρ.region = none from hρ]; simp)

theorem DescClosed.descKeys {P : Set Pos} (hP : DescClosed DD Θ P) {ρ : Pos} (hρ : ρ ∈ P) :
    descKeys DD Θ ρ ⊆ P := fun q ⟨hr, hd⟩ => by
  have := hP ρ hρ q.path hd
  have e : q = ⟨ρ.region, q.path⟩ := by obtain ⟨r, pp⟩ := q; simp only at hr ⊢; rw [hr]
  rw [e]; exact this

/-- A family update at an observed position `ρ`, writing within `ρ`'s
descendants. -/
theorem DescClosed.upd {P : Set Pos} (hP : DescClosed DD Θ P) {A : AEnv} {ρ : Pos}
    {F G : Path → Option Atom} (hρ : ρ ∈ P) (hF : A ρ.region = some (.started F))
    (hG : ∀ π L', G π = some L' → (∃ πc, π = ρ.path ++ πc ∧ InDesc DD Θ ρ.region ρ.path π) ∨ F π = some L')
    (hA : ∀ q l, AObs DD Θ A q (.loc l) → q ∈ P)
    (hφ : ∀ R, AObs DD Θ A ⟨R, []⟩ .phi → ∀ π, RegPath DD Θ R π → (⟨R, π⟩ : Pos) ∈ P) :
    (∀ q l, AObs DD Θ (A.set ρ.region (.started G)) q (.loc l) → q ∈ P) ∧
      (∀ R, AObs DD Θ (A.set ρ.region (.started G)) ⟨R, []⟩ .phi → ∀ π, RegPath DD Θ R π →
        (⟨R, π⟩ : Pos) ∈ P) := by
  refine ⟨fun q l h => ?_, fun R h => ?_⟩
  · rcases AObs.set_inv h with ⟨hr, L', hG', -⟩ | ⟨-, h⟩
    · rcases hG q.path L' hG' with ⟨_, -, hd⟩ | hF'
      · have := hP ρ hρ q.path hd
        have e : q = ⟨ρ.region, q.path⟩ := by obtain ⟨r, pp⟩ := q; simp only at hr ⊢; rw [hr]
        rw [e]; exact this
      · exact hA q ⟨_, q⟩ ⟨h.1, Or.inr ⟨F, L', hr ▸ hF, hF', rfl⟩⟩
    · exact hA q l h
  · rcases AObs.set_inv h with ⟨-, h'⟩ | ⟨-, h⟩
    · obtain ⟨_, _, h''⟩ := h'; exact nomatch h''
    · exact hφ R h

theorem famDescUpdate_desc {F : Path → Option Atom} {ρ : Pos} {L : Atom} : ∀ π L',
    famDescUpdate DD Θ F ρ.region ρ.path L π = some L' →
      (∃ πc, π = ρ.path ++ πc ∧ InDesc DD Θ ρ.region ρ.path π) ∨ F π = some L' := by
  intro π L' h
  unfold famDescUpdate at h
  split_ifs at h with hd
  · have hd' := hd
    obtain ⟨-, -, πc, -, -, -, e⟩ := hd'; exact Or.inl ⟨πc, e, hd⟩
  · exact Or.inr h

/-- The goal of `HasType.writes_inR`. -/
def WritesGoalR (P : Set Pos) (J : Judg) (D : HasType DD FD Θ J) : Prop :=
  D.ClauseComplete →
    (∀ q l, AObs DD Θ J.A q (.loc l) → q ∈ P) →
    (∀ R, AObs DD Θ J.A ⟨R, []⟩ .phi → ∀ π, RegPath DD Θ R π → (⟨R, π⟩ : Pos) ∈ P) →
    tracesW D.traces ⊆ P ∧ (∀ q l, AObs DD Θ J.A' q (.loc l) → q ∈ P) ∧
      (∀ R, AObs DD Θ J.A' ⟨R, []⟩ .phi → ∀ π, RegPath DD Θ R π → (⟨R, π⟩ : Pos) ∈ P)

def PWritesGoalR (P : Set Pos) (J : PJudg) (D : PatType DD FD Θ J) : Prop :=
  D.ClauseComplete →
    (∀ q l, AObs DD Θ J.A q (.loc l) → q ∈ P) →
    (∀ R, AObs DD Θ J.A ⟨R, []⟩ .phi → ∀ π, RegPath DD Θ R π → (⟨R, π⟩ : Pos) ∈ P) →
    tracesW D.traces ⊆ P ∧ (∀ q l, AObs DD Θ J.A' q (.loc l) → q ∈ P) ∧
      (∀ R, AObs DD Θ J.A' ⟨R, []⟩ .phi → ∀ π, RegPath DD Θ R π → (⟨R, π⟩ : Pos) ∈ P)

/-- The working-set induction: every node, read at its own extension `Θ'` of
the root's `Θ`, writes within `P` or outside the root's `dom Θ`. -/
theorem HasType.writes_inR_aux (P : Set Pos) (hP : DescClosed DD Θ P) {J : Judg} (D : HasType DD FD Θ J) :
    WritesGoalR (P ∪ {q | Θ q.region = none}) J D := by
  set P' : Set Pos := P ∪ {q | Θ q.region = none} with hP'def
  refine HasType.rec (motive_1 := fun Θ' J D => Theta.Ext Θ Θ' → WritesGoalR P' J D)
    (motive_2 := fun Θ' J D => Theta.Ext Θ Θ' → PWritesGoalR P' J D)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
    (Theta.Ext.refl Θ)
  case tVar =>
    intro Θ' Γ Sg C A N U x τ τR l hΓ hS hR hτ hext _ hA hφ
    exact ⟨by simp [HasType.traces, tracesW_nil], hA, hφ⟩
  case tLoc =>
    intro Θ' Γ Sg C A N U τ τR l hS hR hτ hext _ hA hφ
    exact ⟨by simp [HasType.traces, tracesW_nil], hA, hφ⟩
  case tLet =>
    intro Θ' Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hext hcc hA hφ
    obtain ⟨w₁, a₁, φ₁⟩ := ih₁ hext hcc.1 hA hφ
    obtain ⟨w₂, a₂, φ₂⟩ := ih₂ hext hcc.2 a₁ φ₁
    refine ⟨?_, a₂, φ₂⟩
    show tracesW {t | ∃ t₁ ∈ D₁.traces, ∃ t₂ ∈ D₂.traces, t = t₁ ++ t₂} ⊆ P'
    rw [tracesW_append (D₁.traces_nonempty hcc.1) (D₂.traces_nonempty hcc.2)]
    exact Set.union_subset w₁ w₂
  case tCase =>
    intro Θ' Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hext hcc hA hφ
    obtain ⟨hne, -, hcl⟩ := hcc
    have h0 : 0 < pats.length := List.length_pos_of_ne_nil hne
    have hp := fun i : Fin pats.length => ihp i hext (hcl i) hA hφ
    refine ⟨?_, (hp ⟨0, h0⟩).2⟩
    show tracesW (⋃ i, (Dpat i).traces) ⊆ P'
    rw [tracesW_iUnion]
    exact Set.iUnion_subset fun i => (hp i).1
  case tStart =>
    intro Θ' Γ Sg C A N U A'' N'' U' L R τ e t hA₀ hτ hfresh hN'' hres D ih hext hcc hA hφ
    have hfam : famKeys DD Θ' R ⊆ P' := fun q ⟨hr, hrp⟩ => by
      have := hφ R hA₀ q.path (hr ▸ hrp)
      have e : q = ⟨R, q.path⟩ := by obtain ⟨r, pp⟩ := q; simp only at hr ⊢; rw [hr]
      rw [e]; exact this
    have hA' : ∀ q l, AObs DD Θ' (A.start DD Θ' R L) q (.loc l) → q ∈ P' := by
      intro q l h
      rcases AObs.set_inv (A := A) (R := R) h with ⟨hr, L', hG, -⟩ | ⟨-, h⟩
      · unfold constFam at hG; split_ifs at hG with hrp
        exact hfam ⟨hr, hr ▸ hrp⟩
      · exact hA q l h
    have hφ' : ∀ R', AObs DD Θ' (A.start DD Θ' R L) ⟨R', []⟩ .phi → ∀ π, RegPath DD Θ' R' π →
        (⟨R', π⟩ : Pos) ∈ P' := by
      intro R' h
      rcases AObs.set_inv (A := A) (R := R) h with ⟨-, h'⟩ | ⟨-, h⟩
      · obtain ⟨_, _, h''⟩ := h'; exact nomatch h''
      · exact hφ R' h
    obtain ⟨w, a, φ⟩ := ih hext hcc hA' hφ'
    refine ⟨?_, a, φ⟩
    show tracesW {t | ∃ t' ∈ D.traces, t = {.read ⟨R, []⟩} :: famWritesLoc (DD := DD) (Θ := Θ') R L :: t'} ⊆ P'
    rw [tracesW_cons2 (D.traces_nonempty hcc), blockKeys_read, blockKeys_famWritesLoc, Set.empty_union]
    exact Set.union_subset hfam w
  case tAdvTags =>
    intro Θ' Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA₀ hN₀ hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hext hcc hA hφ
    have hPc := hP.ext hext
    have hρ := hA ρ _ hA₀
    obtain ⟨a₀, φ₀⟩ := hPc.upd hρ hF famDescUpdate_desc hA hφ
    obtain ⟨w, a, φ⟩ := ih hext hcc a₀ φ₀
    refine ⟨?_, a, φ⟩
    show tracesW {t | ∃ t' ∈ D.traces, t = {.read ρ} :: descWrites (DD := DD) (Θ := Θ') ρ L :: t'} ⊆ P'
    rw [tracesW_cons2 (D.traces_nonempty hcc), blockKeys_read, blockKeys_descWrites, Set.empty_union]
    exact Set.union_subset (hPc.descKeys hρ) w
  case tAdvField =>
    intro Θ' Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA₀ hN₀ hS hU₀ hty hchain hfresh hN''
      hres hF D ih hext hcc hA hφ
    have hPc := hP.ext hext
    have hρ := hA ρ _ hA₀
    obtain ⟨a₀, φ₀⟩ := hPc.upd (G := famUpdate F ρ.path L) hρ hF (fun π L' h => by
      by_cases e : π = ρ.path
      · subst e
        refine Or.inl ⟨[], by simp, ?_⟩
        obtain ⟨τR, hτR, hpo⟩ := hA₀.1
        obtain ⟨τp, hTp⟩ := PathOf.typeAt hpo
        exact ⟨τR, τp, [], hτR, hTp, .nil _, by simp⟩
      · simp only [famUpdate, Function.update_of_ne e] at h; exact Or.inr h) hA hφ
    obtain ⟨w, a, φ⟩ := ih hext hcc a₀ φ₀
    refine ⟨?_, a, φ⟩
    show tracesW {t | ∃ t' ∈ D.traces, t = {.read ρ} :: {.write ρ (.loc ⟨L, ρ⟩)} :: t'} ⊆ P'
    rw [tracesW_cons2 (D.traces_nonempty hcc), blockKeys_read, blockKeys_write, Set.empty_union]
    exact Set.union_subset (Set.singleton_subset_iff.2 hρ) w
  case tAfter =>
    intro Θ' Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA₀ hS hR hτ' hU₀ hN₀ hnonroot hbelow hfresh
      hN'' hres hF D ih hext hcc hA hφ
    have hPc := hP.ext hext
    have hρ := hA ρ _ hA₀
    obtain ⟨a₀, φ₀⟩ := hPc.upd hρ hF famDescUpdate_desc hA hφ
    obtain ⟨w, a, φ⟩ := ih hext hcc a₀ φ₀
    refine ⟨?_, a, φ⟩
    show tracesW {t | ∃ t' ∈ D.traces, t = {.read ρ} :: descWrites (DD := DD) (Θ := Θ') ρ L :: t'} ⊆ P'
    rw [tracesW_cons2 (D.traces_nonempty hcc), blockKeys_read, blockKeys_descWrites, Set.empty_union]
    exact Set.union_subset (hPc.descKeys hρ) w
  case tData =>
    intro Θ' Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN₀ hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihf ihs hext hcc hA hφ
    have hPc := hP.ext hext
    have hρ : ρ ∈ P' := by
      by_cases hp : τs.length - numFactored τs τ > 0
      · exact hA ρ _ (hAentry.1 hp)
      · exact hA ρ _ (hAentry.2 (by omega)).1
    obtain ⟨a₀, φ₀⟩ := hPc.upd hρ hF famDescUpdate_desc hA hφ
    refine ⟨?_, a₀, φ₀⟩
    show tracesW {[{.read ρ}, descWrites (DD := DD) (Θ := Θ') ρ L]} ⊆ P'
    rw [tracesW_pair, blockKeys_read, blockKeys_descWrites, Set.empty_union]
    exact hPc.descKeys hρ
  case tApp =>
    intro Θ' Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN₀ hlink
      hA₀ hlinks hsrcs hothers Dargs ih hext hcc hA hφ
    refine ⟨?_, hA, hφ⟩
    show tracesW {[{.read lout.pos}]} ⊆ P'
    rw [tracesW_single, blockKeys_read]; exact Set.empty_subset _
  case tRegion =>
    intro Θ' Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hext hcc hA hφ
    have hext' : Theta.Ext Θ (Function.update Θ' R (some τ)) := hext.trans (Theta.ext_update hdom τ)
    have hΘR : Θ R = none := by
      cases h : Θ R with
      | none => rfl
      | some τ₀ => rw [hext _ _ h] at hdom; cases hdom
    have hA₁ : ∀ q l, AObs DD (Function.update Θ' R (some τ)) (A.insertUnstarted R) q (.loc l) → q ∈ P' := by
      intro q l h
      by_cases hr : q.region = R
      · obtain ⟨-, ⟨-, he⟩ | ⟨F, L, hF, -, -⟩⟩ := h
        · cases he
        · rw [hr] at hF; simp [AEnv.insertUnstarted] at hF
      · refine hA q l ?_
        rw [← AObs.theta_update_ne hr]
        exact (aobs_congr_A (by simp [AEnv.insertUnstarted, Function.update_of_ne hr]) _).1 h
    have hφ₁ : ∀ R', AObs DD (Function.update Θ' R (some τ)) (A.insertUnstarted R) ⟨R', []⟩ .phi →
        ∀ π, RegPath DD (Function.update Θ' R (some τ)) R' π → (⟨R', π⟩ : Pos) ∈ P' := by
      intro R' h π hp
      by_cases hr : R' = R
      · subst hr; exact Or.inr hΘR
      · have h' : AObs DD Θ' A ⟨R', []⟩ .phi := by
          rw [← AObs.theta_update_ne (R := R) (τ := τ) (show (⟨R', []⟩ : Pos).region ≠ R from hr)]
          exact (aobs_congr_A (by simp [AEnv.insertUnstarted, Function.update_of_ne hr]) _).1 h
        refine hφ R' h' π ?_
        obtain ⟨τ₀, h₀, hp₀⟩ := hp
        exact ⟨τ₀, by rwa [Function.update_of_ne hr] at h₀, hp₀⟩
    obtain ⟨w, a, φ⟩ := ih hext' hcc hA₁ hφ₁
    refine ⟨?_, fun q l h => ?_, fun R' h π hp => ?_⟩
    · show tracesW {t | ∃ t' ∈ D.traces, t = traceErase R t'} ⊆ P'
      rw [tracesW_erase]
      exact fun q hq => w hq.1
    · by_cases hr : q.region = R
      · exact absurd h (AObs.not_of_none (by simp [AEnv.remove, hr]) _)
      · refine a q l ?_
        rw [AObs.theta_update_ne hr]
        exact (aobs_congr_A (by simp [AEnv.remove, Function.update_of_ne hr]) _).1 h
    · by_cases hr : R' = R
      · subst hr; exact absurd h (AObs.not_of_none (by simp [AEnv.remove]) _)
      · refine φ R' ?_ π ?_
        · rw [AObs.theta_update_ne (show (⟨R', []⟩ : Pos).region ≠ R from hr)]
          exact (aobs_congr_A (by simp [AEnv.remove, Function.update_of_ne hr]) _).1 h
        · obtain ⟨τ₀, h₀, hp₀⟩ := hp
          exact ⟨τ₀, by rw [Function.update_of_ne hr]; exact h₀, hp₀⟩
  case tPat =>
    intro Θ' τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hext hcc
      hA hφ
    exact ih hext hcc hA hφ

/-- A set `P` of positions closed under typed descent, holding every position
the input allocation environment observes a location at and every position of
a region it holds unstarted, holds every position a derivation writes, and
the same of the output environment (`HasType.writes_in` without asking that
the subject bind no region). -/
theorem HasType.writes_inR (P : Set Pos) (hP : DescClosed DD Θ P) {J : Judg} (D : HasType DD FD Θ J)
    (hcc : D.ClauseComplete) (hA : ∀ q l, AObs DD Θ J.A q (.loc l) → q ∈ P)
    (hφ : ∀ R, AObs DD Θ J.A ⟨R, []⟩ .phi → ∀ π, RegPath DD Θ R π → (⟨R, π⟩ : Pos) ∈ P) :
    tracesW D.traces ⊆ P ∧ (∀ q l, AObs DD Θ J.A' q (.loc l) → q ∈ P) ∧
      (∀ R, AObs DD Θ J.A' ⟨R, []⟩ .phi → ∀ π, RegPath DD Θ R π → (⟨R, π⟩ : Pos) ∈ P) := by
  obtain ⟨w, a, φ⟩ := D.writes_inR_aux P hP hcc (fun q l h => Or.inl (hA q l h))
    (fun R h π hp => Or.inl (hφ R h π hp))
  have hdom := (D.keys_dom hcc).1
  refine ⟨fun q hq => ?_, fun q l h => ?_, fun R h π hp => ?_⟩
  · rcases w hq with h | h
    · exact h
    · have := hdom q hq; rw [show Θ q.region = none from h] at this; simp at this
  · rcases a q l h with h' | h'
    · exact h'
    · obtain ⟨⟨τ, hτ, -⟩, -⟩ := h; rw [show Θ q.region = none from h'] at hτ; cases hτ
  · rcases φ R h π hp with h' | h'
    · exact h'
    · obtain ⟨τ, hτ, -⟩ := hp; rw [show Θ R = none from h'] at hτ; cases hτ

/-! ### The transport -/

/-- lem:transport at lem:preservation-ap, with its restriction (5). `Ds` is the carried body
derivation at the output family's allocation environment `Aₛ` (observing
`L_out` exactly at the family's positions, and ending where it started) and
pending-location set `F`; `A` is the caller's, of its sort, observing `L_out`
at `ρ_out`; `N` holds, beneath `ρ_out`, only `F`'s members (T-App's
sole-occupancy premise) and stands at typed positions; `Ds`'s term binds no
atom of `N` or of `A`'s observations. (`ap_transport`, Results/ApTransport,
without its hypothesis `hrb : e.regionBinders = []`: every region the carried
term binds is outside `dom Θ`, where `A`'s keys, `N` and every observed
position stand, `hAdom`.) -/
theorem ap_transportR (hwf : WfDecl DD) {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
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
    (hAdom : ∀ R, (A R).isSome → (Θ R).isSome) :
    ∃ (A₁' : AEnv) (D' : HasType DD FD Θ ⟨Γ, Sg, C, apA DD Θ A lout F, N ∪ outFam DD lout τ, U, A₁',
        N \ outFam DD lout τ, U', e, t⟩),
      D'.ClauseComplete ∧ (∀ q o, AObs DD Θ A₁' q o ↔ AObs DD Θ (apA DD Θ A lout F) q o) ∧
      ∀ R, (A₁' R).isSome ↔ (apA DD Θ A lout F R).isSome ∨ ((Aₛ' R).isSome ∧ Aₛ R = none) := by
  set A'' := apA DD Θ A lout F with hA''
  set X := N \ outFam DD lout τ with hX
  -- the carried term binds only regions outside `dom Θ`
  have hbnd : ∀ r, (Θ r).isSome → r ∉ e.boundRegions := fun r hr hb => by
    have := Ds.bound_none r hb; rw [this] at hr; cases hr
  have hNb : ∀ l ∈ N, l.pos.region ∉ e.boundRegions := fun l hl =>
    hbnd _ (by obtain ⟨τ₀, h₀, -⟩ := hNty l hl; rw [h₀]; rfl)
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
    ⟨hbN x hx.1, hNb x hx.1⟩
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
    · refine ⟨hbnd _ (by obtain ⟨⟨τ₀, h₀, -⟩, -⟩ := h₁; rw [h₀]; rfl), fun l hl => ?_⟩
      subst hl; exact hbA q l h
  have hkey : ∀ R, (A'' R).isSome → Aₛ R = none → R ∉ e.boundRegions := fun R hR _ => by
    refine hbnd R (hAdom R ?_)
    by_cases hr : R = lout.pos.region
    · subst hr; simp [hF]
    · simpa [hA'', apA, AEnv.set, Function.update_of_ne hr] using hR
  obtain ⟨A₁', D', hcc', hout⟩ := lem_transport hwf Ds hcc A'' hwfA'' hag hav hkey X
    (fun l hl => (hcen l hl).1) (fun l hl => (hcen l hl).2.1)
    (fun l hl => ⟨by simpa [Expr.boundAtoms] using hbN l hl.1,
      fun r hr => by rw [Set.mem_singleton_iff.1 hr]; exact hNb l hl.1⟩)
    (fun l hl => (hcen l hl).2.2)
  -- `Ds` writes only at the family's positions
  have hW : tracesW Ds.traces ⊆ outPos DD lout τ :=
    (Ds.writes_inR (outPos DD lout τ) (outPos_closed hR hτ) hcc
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
