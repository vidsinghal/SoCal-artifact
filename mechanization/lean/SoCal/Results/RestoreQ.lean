/-
lem:preservation-le, *Restoring them*: the dropped families come back. Setting
the keys of a set `Q` of regions no subject names to `φ` in both allocation
environments of a derivation leaves a derivation: no rule reads or writes `A`
at a region its subject does not name, a `letregion` binds a region its subject
names, and a freshness premise reads `A`'s atoms (which `φ` adds none of) and
its keys at the bound region (which is not in `Q`).

The text reaches the same derivation through lem:transport at `Δ_N = ∅`, one
region at a time; the direct induction here needs neither agreement nor
avoidance, and restores all of `Q` at once.
-/
import SoCal.Results.StrengthenQ
import SoCal.Results.InertRestore
import SoCal.Results.RegionBinders
import SoCal.Results.WeakenU

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

def Judg.restore (Q : Finset Region) (J : Judg) : Judg :=
  { J with A := J.A.restoreSet Q, A' := J.A'.restoreSet Q }
def PJudg.restore (Q : Finset Region) (J : PJudg) : PJudg :=
  { J with A := J.A.restoreSet Q, A' := J.A'.restoreSet Q }

theorem AEnv.restoreSet_ne {A : AEnv} {Q : Finset Region} {R : Region} (h : R ∉ Q) :
    A.restoreSet Q R = A R := by
  simp [AEnv.restoreSet, h]

theorem AEnv.restoreSet_update_comm {A : AEnv} {Q : Finset Region} {R' : Region} (h : R' ∉ Q)
    (v : Option AState) : AEnv.restoreSet (Function.update A R' v) Q = Function.update (A.restoreSet Q) R' v := by
  funext R
  by_cases hR : R = R'
  · subst hR; simp [AEnv.restoreSet, h]
  · by_cases hQ : R ∈ Q <;> simp [AEnv.restoreSet, Function.update_of_ne hR, hQ]

theorem AObs.restoreSet_iff {A : AEnv} {Q : Finset Region} {q : Pos} (h : q.region ∉ Q) (o : Obs) :
    AObs DD Θ (A.restoreSet Q) q o ↔ AObs DD Θ A q o := by
  simp only [AObs, AEnv.restoreSet_ne h]

theorem AEnv.atoms_restoreSet {A : AEnv} {Q : Finset Region} {a : Atom} (h : a ∈ (A.restoreSet Q).atoms) :
    a ∈ A.atoms := by
  obtain ⟨R, F, π, hF, hπ⟩ := h
  by_cases hR : R ∈ Q
  · simp [AEnv.restoreSet, hR] at hF
  · rw [AEnv.restoreSet_ne hR] at hF; exact ⟨R, F, π, hF, hπ⟩

theorem AtomFreshEnvs.restoreSet_A {a : Atom} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} (h : AtomFreshEnvs a Γ Sg C A N U) (Q : Finset Region) :
    AtomFreshEnvs a Γ Sg C (A.restoreSet Q) N U :=
  ⟨h.1, h.2.1, h.2.2.1, fun h' => h.2.2.2.1 (AEnv.atoms_restoreSet h'), h.2.2.2.2⟩

theorem RegionFreshEnvs.restoreSet_A {R' : Region} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} (h : RegionFreshEnvs R' Γ Sg C A N U) {Q : Finset Region} (hne : R' ∉ Q) :
    RegionFreshEnvs R' Γ Sg C (A.restoreSet Q) N U := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun hR' => h.2.2.2.1 ?_, h.2.2.2.2⟩
  simpa [AEnv.regionsOcc, AEnv.restoreSet_ne hne] using hR'

set_option maxHeartbeats 1000000 in
/-- Restoring, at `φ`, the keys of a set `Q` of regions no subject names in
both allocation environments of `D` leaves a derivation. -/
theorem HasType.restoreQ (Q : Finset Region) {J : Judg} (D : HasType DD FD Θ J)
    (hQ : ∀ R ∈ Q, R ∉ J.e.regions) : Nonempty (HasType DD FD Θ (J.restore Q)) := by
  refine HasType.rec
    (motive_1 := fun Θ J _ => (∀ R ∈ Q, R ∉ J.e.regions) → Nonempty (HasType DD FD Θ (J.restore Q)))
    (motive_2 := fun Θ J _ => (∀ R ∈ Q, R ∉ J.pat.regions) → Nonempty (PatType DD FD Θ (J.restore Q)))
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat
    D hQ
  case tVar =>
    intro Θ Γ Sg C A N U x τ τR l hΓ hS hR hτ _
    exact ⟨.tVar Γ Sg C (A.restoreSet Q) N U x τ τR l hΓ hS hR hτ⟩
  case tLoc =>
    intro Θ Γ Sg C A N U τ τR l hS hR hτ _
    exact ⟨.tLoc Γ Sg C (A.restoreSet Q) N U τ τR l hS hR hτ⟩
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hQ
    obtain ⟨D₁'⟩ := ih₁ (fun R hR h => hQ R hR (by
      simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons,
        List.map_append, List.mem_append, List.mem_cons] at h ⊢
      tauto))
    obtain ⟨D₂'⟩ := ih₂ (fun R hR h => hQ R hR (by
      simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons,
        List.map_append, List.mem_append, List.mem_cons] at h ⊢
      tauto))
    exact ⟨.tLet Γ Sg C (A.restoreSet Q) N U (A'.restoreSet Q) N' U' (A''.restoreSet Q) N'' U'' x τ₁ l
      e₁ e₂ t₂ D₁' D₂'⟩
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hQ
    obtain ⟨-, ⟨Dv'⟩⟩ := Dv.val_any_A trivial (A.restoreSet Q)
    have hsub : ∀ i : Fin pats.length, ∀ R ∈ Q, R ∉ pats[i].regions :=
      fun i R hR h => hQ R hR (Pat.regions_sub_case (List.getElem_mem i.2) h)
    exact ⟨.tCase Γ Sg C (A.restoreSet Q) N U (A'.restoreSet Q) N' U' v τs'' ls pats t Dv' hd hc
      fun i => (ihp i (hsub i)).some⟩
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R' τ e t hA hτ hfresh hN'' hres D ih hQ
    have hne : R' ∉ Q := fun h => hQ R' h (by simp [Expr.regions, Expr.locs, locRegions, Loc.root])
    obtain ⟨D'⟩ := ih (fun R hR h => hQ R hR (by
      simp only [Expr.regions, Expr.locs, Expr.bareRegions, LocExpr.locs, LocExpr.bareRegions,
        locRegions, List.map_cons, List.map_append, List.mem_append, List.mem_cons] at h ⊢
      tauto))
    have hc : (A.start DD Θ R' L).restoreSet Q = (A.restoreSet Q).start DD Θ R' L :=
      AEnv.restoreSet_update_comm hne _
    have hA' : AObs DD Θ (A.restoreSet Q) ⟨R', []⟩ .phi := (AObs.restoreSet_iff hne _).2 hA
    exact ⟨.tStart Γ Sg C (A.restoreSet Q) N U (A''.restoreSet Q) N'' U' L R' τ e t hA' hτ
      (hfresh.restoreSet_A Q) hN'' hres (HasType.cast (by simp only [Judg.restore]; rw [hc]) D')⟩
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hQ
    have hne : ρ.region ∉ Q := fun h => hQ _ h (by simp [Expr.regions, Expr.locs, locRegions])
    obtain ⟨D'⟩ := ih (fun R hR h => hQ R hR (by
      simp only [Expr.regions, Expr.locs, Expr.bareRegions, LocExpr.locs, LocExpr.bareRegions,
        locRegions, List.map_cons, List.map_append, List.mem_append, List.mem_cons] at h ⊢
      tauto))
    exact ⟨.tAdvTags Γ Sg C (A.restoreSet Q) N U (A''.restoreSet Q) N'' U' L L' L₀ ρ K τR τp τs F e t
      ((AObs.restoreSet_iff hne _).2 hA) hN hR hτp hK hself hroot hchain hothers (hfresh.restoreSet_A Q)
      hN'' hres (by rw [AEnv.restoreSet_ne hne]; exact hF)
      (HasType.cast (by simp only [Judg.restore, Judg.mk.injEq, AEnv.set, AEnv.restoreSet_update_comm hne,
        and_self]) D')⟩
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hQ
    have hne : ρ.region ∉ Q := fun h => hQ _ h (by simp [Expr.regions, Expr.locs, locRegions])
    obtain ⟨D'⟩ := ih (fun R hR h => hQ R hR (by
      simp only [Expr.regions, Expr.locs, Expr.bareRegions, LocExpr.locs, LocExpr.bareRegions,
        locRegions, List.map_cons, List.map_append, List.mem_append, List.mem_cons] at h ⊢
      tauto))
    exact ⟨.tAdvField Γ Sg C (A.restoreSet Q) N U (A''.restoreSet Q) N'' U' L L' L₀ ρ K j τ' F e t
      ((AObs.restoreSet_iff hne _).2 hA) hN hS hU hty hchain (hfresh.restoreSet_A Q) hN'' hres
      (by rw [AEnv.restoreSet_ne hne]; exact hF)
      (HasType.cast (by simp only [Judg.restore, Judg.mk.injEq, AEnv.set, AEnv.restoreSet_update_comm hne,
        and_self]) D')⟩
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hQ
    have hne : ρ.region ∉ Q := fun h => hQ _ h (by simp [Expr.regions, Expr.locs, locRegions])
    obtain ⟨D'⟩ := ih (fun R hR h => hQ R hR (by
      simp only [Expr.regions, Expr.locs, Expr.bareRegions, LocExpr.locs, LocExpr.bareRegions,
        locRegions, List.map_cons, List.map_append, List.mem_append, List.mem_cons] at h ⊢
      tauto))
    exact ⟨.tAfter Γ Sg C (A.restoreSet Q) N U (A''.restoreSet Q) N'' U' L L' ρ τR τ' F e t
      ((AObs.restoreSet_iff hne _).2 hA) hS hR hτ' hU hN hnonroot hbelow (hfresh.restoreSet_A Q) hN''
      hres (by rw [AEnv.restoreSet_ne hne]; exact hF)
      (HasType.cast (by simp only [Judg.restore, Judg.mk.injEq, AEnv.set, AEnv.restoreSet_update_comm hne,
        and_self]) D')⟩
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihfac ihself hQ
    have hne : ρ.region ∉ Q := fun h => hQ _ h (by simp [Expr.regions, Expr.locs, locRegions])
    have hAentry' := hAentry
    simp only [← AObs.restoreSet_iff (A := A) (Q := Q) hne] at hAentry'
    let Dfac' := fun j => ((Dfac j).val_any_A trivial (A.restoreSet Q)).2.some
    let Dself' := fun t => ((Dself t).val_any_A trivial (A.restoreSet Q)).2.some
    let D' := HasType.tData Γ Sg C (A.restoreSet Q) N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀
      hfac htags hafter hN hlink hNchain hbelow hAentry' hUfac hUself
      (by rw [AEnv.restoreSet_ne hne]; exact hF) Dfac' Dself'
    have hc : (A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L))).restoreSet Q =
        (A.restoreSet Q).set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L)) :=
      AEnv.restoreSet_update_comm hne _
    exact ⟨HasType.cast (by simp only [Judg.restore]; rw [hc]) D'⟩
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink
      hA hlinks hsrcs hothers Dargs ihargs hQ
    have hne : lout.pos.region ∉ Q := fun h => hQ _ h (by
      simp only [Expr.regions, Expr.locs, locRegions, List.mem_append, List.mem_map]
      exact Or.inl ⟨lout, Or.inl (List.mem_of_getElem? hout), rfl⟩)
    let Dargs' := fun i => ((Dargs i).val_any_A trivial (A.restoreSet Q)).2.some
    exact ⟨.tApp Γ Sg C (A.restoreSet Q) N U f ts xs body locs vs lout τro hfun hshape hlocs hcons
      hout hR hτ hN hlink ((AObs.restoreSet_iff hne _).2 hA) hlinks hsrcs hothers Dargs'⟩
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R' τ e t hdom hfresh D hne hNR hUR ih hQ
    have hne' : R' ∉ Q := fun h => hQ R' h (by simp [Expr.regions, Expr.bareRegions])
    obtain ⟨D'⟩ := ih (fun R hR h => hQ R hR (by
      simp only [Expr.regions, Expr.locs, Expr.bareRegions, List.mem_append, List.mem_cons] at h ⊢
      tauto))
    have hc : (A''.restoreSet Q).remove R' = (A''.remove R').restoreSet Q := by
      simp only [AEnv.remove]; exact (AEnv.restoreSet_update_comm hne' none).symm
    exact ⟨HasType.cast (by dsimp only [Judg.restore]; rw [hc])
      (.tRegion Γ Sg C (A.restoreSet Q) N U (A''.restoreSet Q) N' U' R' τ e t hdom
        (hfresh.restoreSet_A hne')
        (HasType.cast (by simp only [Judg.restore, AEnv.insertUnstarted, AEnv.restoreSet_update_comm hne'])
          D') hne hNR hUR)⟩
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hQ
    obtain ⟨D'⟩ := ih (fun R hR h => hQ R hR (by
      simp only [Pat.regions, Expr.regions, Pat.locs, Pat.bareRegions, locRegions, List.map_append,
        List.mem_append] at h ⊢
      tauto))
    exact ⟨.tPat τs'' ls Γ Sg C (A.restoreSet Q) N U (A'.restoreSet Q) N' U' K bs e t τs hK hn hbind
      (fun b hb => (hfresh b hb).restoreSet_A Q) hLd hxd hres D'⟩


/-! ### Restoring keys the input lacks, at a clause-complete derivation -/

theorem AObs.region_notin {A : AEnv} {Q : Finset Region} (hQ : ∀ R ∈ Q, A R = none) {q : Pos} {o : Obs}
    (h : AObs DD Θ A q o) : q.region ∉ Q := by
  intro hq
  obtain ⟨-, ⟨h1, -⟩ | ⟨F, L, h1, -⟩⟩ := h <;> simp [hQ _ hq] at h1

theorem AEnv.update_none {A : AEnv} {Q : Finset Region} (hQ : ∀ R ∈ Q, A R = none) {R' : Region}
    (hR' : R' ∉ Q) (v : Option AState) : ∀ R ∈ Q, Function.update A R' v R = none := fun R hR => by
  have hne : R ≠ R' := fun e => hR' (e ▸ hR)
  rw [Function.update_of_ne hne]; exact hQ R hR

set_option maxHeartbeats 1000000 in
/-- Restoring, at `φ`, keys of a set `Q` the input allocation environment lacks
and no `letregion` of the subject binds leaves a derivation, at a
clause-complete `D`: such a derivation reads and writes `A` only at keys it
has, and gains a key only at a `letregion` binder (`HasType.outKeys`). -/
theorem HasType.restoreQ' (Q : Finset Region) {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete)
    (hQ : ∀ R ∈ Q, J.A R = none ∧ R ∉ J.e.boundRegions) : Nonempty (HasType DD FD Θ (J.restore Q)) := by
  refine HasType.rec
    (motive_1 := fun Θ J D => D.ClauseComplete → (∀ R ∈ Q, J.A R = none ∧ R ∉ J.e.boundRegions) →
      Nonempty (HasType DD FD Θ (J.restore Q)))
    (motive_2 := fun Θ J D => D.ClauseComplete →
      (∀ R ∈ Q, J.A R = none ∧ R ∉ J.pat.regionBinders.map Prod.fst) →
      Nonempty (PatType DD FD Θ (J.restore Q)))
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat
    D hcc hQ
  case tVar =>
    intro Θ Γ Sg C A N U x τ τR l hΓ hS hR hτ _ _
    exact ⟨.tVar Γ Sg C (A.restoreSet Q) N U x τ τR l hΓ hS hR hτ⟩
  case tLoc =>
    intro Θ Γ Sg C A N U τ τR l hS hR hτ _ _
    exact ⟨.tLoc Γ Sg C (A.restoreSet Q) N U τ τR l hS hR hτ⟩
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc hQ
    have hb : ∀ R ∈ Q, R ∉ e₁.boundRegions ∧ R ∉ e₂.boundRegions := fun R hR => by
      have := (hQ R hR).2
      simp only [Expr.boundRegions, Expr.regionBinders, List.map_append, List.mem_append, not_or] at this
      exact this
    obtain ⟨D₁'⟩ := ih₁ hcc.1 fun R hR => ⟨(hQ R hR).1, (hb R hR).1⟩
    have hA' : ∀ R ∈ Q, A' R = none := fun R hR => by
      cases h : A' R with
      | none => rfl
      | some s =>
        rcases D₁.outKeys hcc.1 R (by simp [h]) with h' | h'
        · have := (hQ R hR).1; simp only at this h'; rw [this] at h'; simp at h'
        · exact absurd h' (hb R hR).1
    obtain ⟨D₂'⟩ := ih₂ hcc.2 fun R hR => ⟨hA' R hR, (hb R hR).2⟩
    exact ⟨.tLet Γ Sg C (A.restoreSet Q) N U (A'.restoreSet Q) N' U' (A''.restoreSet Q) N'' U'' x τ₁ l
      e₁ e₂ t₂ D₁' D₂'⟩
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc hQ
    obtain ⟨-, -, hcl⟩ := hcc
    obtain ⟨-, ⟨Dv'⟩⟩ := Dv.val_any_A trivial (A.restoreSet Q)
    have hsub : ∀ i : Fin pats.length, ∀ R ∈ Q, A R = none ∧ R ∉ pats[i].regionBinders.map Prod.fst :=
      fun i R hR => ⟨(hQ R hR).1, fun h => (hQ R hR).2 (by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
        exact List.mem_map_of_mem (Pat.listRegionBinders_mem (List.getElem_mem i.2) hx))⟩
    exact ⟨.tCase Γ Sg C (A.restoreSet Q) N U (A'.restoreSet Q) N' U' v τs'' ls pats t Dv' hd hc
      fun i => (ihp i (hcl i) (hsub i)).some⟩
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R' τ e t hA hτ hfresh hN'' hres D ih hcc hQ
    have hne : R' ∉ Q := AObs.region_notin (fun R hR => (hQ R hR).1) hA
    obtain ⟨D'⟩ := ih hcc fun R hR => ⟨AEnv.update_none (fun R hR => (hQ R hR).1) hne _ R hR,
      by simpa [Expr.boundRegions, Expr.regionBinders] using (hQ R hR).2⟩
    have hc : (A.start DD Θ R' L).restoreSet Q = (A.restoreSet Q).start DD Θ R' L :=
      AEnv.restoreSet_update_comm hne _
    have hA' : AObs DD Θ (A.restoreSet Q) ⟨R', []⟩ .phi := (AObs.restoreSet_iff hne _).2 hA
    exact ⟨.tStart Γ Sg C (A.restoreSet Q) N U (A''.restoreSet Q) N'' U' L R' τ e t hA' hτ
      (hfresh.restoreSet_A Q) hN'' hres (HasType.cast (by simp only [Judg.restore]; rw [hc]) D')⟩
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc hQ
    have hne : ρ.region ∉ Q := AObs.region_notin (fun R hR => (hQ R hR).1) hA
    obtain ⟨D'⟩ := ih hcc fun R hR => ⟨AEnv.update_none (fun R hR => (hQ R hR).1) hne _ R hR,
      by simpa [Expr.boundRegions, Expr.regionBinders] using (hQ R hR).2⟩
    exact ⟨.tAdvTags Γ Sg C (A.restoreSet Q) N U (A''.restoreSet Q) N'' U' L L' L₀ ρ K τR τp τs F e t
      ((AObs.restoreSet_iff hne _).2 hA) hN hR hτp hK hself hroot hchain hothers (hfresh.restoreSet_A Q)
      hN'' hres (by rw [AEnv.restoreSet_ne hne]; exact hF)
      (HasType.cast (by simp only [Judg.restore, Judg.mk.injEq, AEnv.set, AEnv.restoreSet_update_comm hne,
        and_self]) D')⟩
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hcc hQ
    have hne : ρ.region ∉ Q := AObs.region_notin (fun R hR => (hQ R hR).1) hA
    obtain ⟨D'⟩ := ih hcc fun R hR => ⟨AEnv.update_none (fun R hR => (hQ R hR).1) hne _ R hR,
      by simpa [Expr.boundRegions, Expr.regionBinders] using (hQ R hR).2⟩
    exact ⟨.tAdvField Γ Sg C (A.restoreSet Q) N U (A''.restoreSet Q) N'' U' L L' L₀ ρ K j τ' F e t
      ((AObs.restoreSet_iff hne _).2 hA) hN hS hU hty hchain (hfresh.restoreSet_A Q) hN'' hres
      (by rw [AEnv.restoreSet_ne hne]; exact hF)
      (HasType.cast (by simp only [Judg.restore, Judg.mk.injEq, AEnv.set, AEnv.restoreSet_update_comm hne,
        and_self]) D')⟩
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc hQ
    have hne : ρ.region ∉ Q := AObs.region_notin (fun R hR => (hQ R hR).1) hA
    obtain ⟨D'⟩ := ih hcc fun R hR => ⟨AEnv.update_none (fun R hR => (hQ R hR).1) hne _ R hR,
      by simpa [Expr.boundRegions, Expr.regionBinders] using (hQ R hR).2⟩
    exact ⟨.tAfter Γ Sg C (A.restoreSet Q) N U (A''.restoreSet Q) N'' U' L L' ρ τR τ' F e t
      ((AObs.restoreSet_iff hne _).2 hA) hS hR hτ' hU hN hnonroot hbelow (hfresh.restoreSet_A Q) hN''
      hres (by rw [AEnv.restoreSet_ne hne]; exact hF)
      (HasType.cast (by simp only [Judg.restore, Judg.mk.injEq, AEnv.set, AEnv.restoreSet_update_comm hne,
        and_self]) D')⟩
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihfac ihself hcc hQ
    have hne : ρ.region ∉ Q := fun h => by have := (hQ _ h).1; simp only at this; rw [this] at hF; cases hF
    have hAentry' := hAentry
    simp only [← AObs.restoreSet_iff (A := A) (Q := Q) hne] at hAentry'
    let Dfac' := fun j => ((Dfac j).val_any_A trivial (A.restoreSet Q)).2.some
    let Dself' := fun t => ((Dself t).val_any_A trivial (A.restoreSet Q)).2.some
    let D' := HasType.tData Γ Sg C (A.restoreSet Q) N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀
      hfac htags hafter hN hlink hNchain hbelow hAentry' hUfac hUself
      (by rw [AEnv.restoreSet_ne hne]; exact hF) Dfac' Dself'
    have hc : (A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L))).restoreSet Q =
        (A.restoreSet Q).set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L)) :=
      AEnv.restoreSet_update_comm hne _
    exact ⟨HasType.cast (by simp only [Judg.restore]; rw [hc]) D'⟩
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink
      hA hlinks hsrcs hothers Dargs ihargs hcc hQ
    have hne : lout.pos.region ∉ Q := AObs.region_notin (fun R hR => (hQ R hR).1) hA
    let Dargs' := fun i => ((Dargs i).val_any_A trivial (A.restoreSet Q)).2.some
    exact ⟨.tApp Γ Sg C (A.restoreSet Q) N U f ts xs body locs vs lout τro hfun hshape hlocs hcons
      hout hR hτ hN hlink ((AObs.restoreSet_iff hne _).2 hA) hlinks hsrcs hothers Dargs'⟩
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R' τ e t hdom hfresh D hne hNR hUR ih hcc hQ
    have hne' : R' ∉ Q := fun h => (hQ R' h).2 (by simp [Expr.boundRegions, Expr.regionBinders])
    obtain ⟨D'⟩ := ih hcc fun R hR => ⟨by
        simp only [AEnv.insertUnstarted]
        exact AEnv.update_none (fun R hR => (hQ R hR).1) hne' _ R hR,
      fun h => (hQ R hR).2 (by
        simp only [Expr.boundRegions, Expr.regionBinders, List.map_cons, List.mem_cons] at h ⊢
        exact Or.inr h)⟩
    have hc : (A''.restoreSet Q).remove R' = (A''.remove R').restoreSet Q := by
      simp only [AEnv.remove]; exact (AEnv.restoreSet_update_comm hne' none).symm
    exact ⟨HasType.cast (by dsimp only [Judg.restore]; rw [hc])
      (.tRegion Γ Sg C (A.restoreSet Q) N U (A''.restoreSet Q) N' U' R' τ e t hdom
        (hfresh.restoreSet_A hne')
        (HasType.cast (by simp only [Judg.restore, AEnv.insertUnstarted, AEnv.restoreSet_update_comm hne'])
          D') hne hNR hUR)⟩
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc hQ
    obtain ⟨D'⟩ := ih hcc fun R hR => ⟨(hQ R hR).1,
      by simpa [Expr.boundRegions, Pat.regionBinders] using (hQ R hR).2⟩
    exact ⟨.tPat τs'' ls Γ Sg C (A.restoreSet Q) N U (A'.restoreSet Q) N' U' K bs e t τs hK hn hbind
      (fun b hb => (hfresh b hb).restoreSet_A Q) hLd hxd hres D'⟩

end SoCal
