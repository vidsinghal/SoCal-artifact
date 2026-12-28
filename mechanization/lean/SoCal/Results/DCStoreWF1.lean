/-
lem:preservation-dc, output store well-formedness, the clauses read directly
(the proof's "Output store well-formedness, clause by clause"): complete,
constraints, nursery, the three claims clauses, chains, straddler, entry-max and
nursery-cross, at `Σ ∪ {L^ρ}, C, A_o, N_o, U_o, M, S⁺`.
-/
import SoCal.Results.DCAlloc
import SoCal.Results.ReadyNursery
import SoCal.Results.WriteOnceDatacon

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- (R1) of `dc_root_facts`: lem:constructor-restores at `D_step`'s outputs. -/
def DCFam (Ao : AEnv) (No Uo : LocSet) (S : Store) (M : MEnv) (K : Con) (L : Atom) (ρ : Pos) (i : ℕ)
    (CF : Key → Option Cursor) (τ : Ty) (f : Cursor) : Prop :=
  ∀ π', PathOf DD τ π' → ∃ iπ, (Cursor.mk i CF).proj π' = some iπ ∧
    AObs DD Θ Ao (ρ.extend π') (.loc ⟨L, ρ.extend π'⟩) ∧ (⟨L, ρ.extend π'⟩ : Loc) ∉ No ∧
    MRes DD Θ M ⟨L, ρ.extend π'⟩ iπ ∧
    (∀ τ', TypeAt DD τ π' τ' →
      (∃ g, Nonempty (VWF DD (S ++ [(⟨ρ, i⟩, K)]) (ρ.extend π') iπ τ' g)) ∨
        iπ.idx ∉ Store.domAt (S ++ [(⟨ρ, i⟩, K)]) (ρ.extend π')) ∧
    (π' = [] → ∀ g, Nonempty (VWF DD (S ++ [(⟨ρ, i⟩, K)]) ρ (.mk i CF) τ g) → g = f) ∧
    (π' ≠ [] → ∀ x ∈ No, x.pos ≠ ρ.extend π') ∧
    (π' ≠ [] → ∀ Lu, (⟨Lu, ρ.extend π'⟩ : Loc) ∈ Uo →
      ∃ τu eu, PosTy DD Θ (ρ.extend π') τu ∧
        Nonempty (VWF DD (S ++ [(⟨ρ, i⟩, K)]) (ρ.extend π') (MGet DD Θ M ⟨Lu, ρ.extend π'⟩) τu eu) ∧
        eu = endOf DD Θ S M ⟨Lu, ρ.extend π'⟩ ∧
        ∀ πe, PathOf DD τu πe → eu.ix πe ≤ iπ.ix πe ∧
          ∀ g, Nonempty (VWF DD (S ++ [(⟨ρ, i⟩, K)]) (ρ.extend π') iπ τu g) → eu.ix πe ≤ g.ix πe)

/-- At a family position with an allocation observation, (R1) names the entry
and leaves `N_o` no member there below `ρ`. -/
theorem DCFam.at {Ao : AEnv} {No Uo : LocSet} {S : Store} {M : MEnv} {K : Con} {L : Atom} {ρ : Pos} {i : ℕ}
    {CF : Key → Option Cursor} {τ : Ty} {f : Cursor} (h : DCFam (DD := DD) (Θ := Θ) Ao No Uo S M K L ρ i CF τ f)
    (hτ : PosTy DD Θ ρ τ) {q : Pos} (hq : InFam ρ q) {E : Loc} (hE : AObs DD Θ Ao q (.loc E)) :
    ∃ π', q = ρ.extend π' ∧ PathOf DD τ π' ∧ E = ⟨L, q⟩ ∧ E ∉ No ∧
      (π' ≠ [] → ∀ x ∈ No, x.pos ≠ q) := by
  obtain ⟨π', rfl, hπ', -⟩ := hq.typed hτ hE.1
  obtain ⟨iπ, -, hobsL, hLNo, -, -, -, hnone, -⟩ := h π' hπ'
  obtain rfl := Obs.loc.inj (AObs.functional hE hobsL)
  exact ⟨π', rfl, hπ', rfl, hLNo, hnone⟩

/-! ### Constraints over the extended store -/

theorem CReal.extend {S S' : Store} (hext : ∃ T, S' = S ++ T) {C : CEnv} {M : MEnv} (h : CReal DD Θ S C M) :
    CReal DD Θ S' C M := by
  intro l le hle
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h l le hle
  refine ⟨h1, h2, h3, h4, fun t ht => ⟨(h5 t ht).1, fun c c' hc hc' => ?_⟩,
    fun l' K j t ht => ⟨(h6 l' K j t ht).1, fun c c' hc hc' => ?_⟩⟩
  · obtain ⟨D⟩ := (h5 t ht).2 c c' hc hc'; exact ⟨D.extend hext⟩
  · obtain ⟨cK, g, hK, ⟨D⟩, heq⟩ := (h6 l' K j t ht).2 c c' hc hc'
    exact ⟨cK, g, hK, ⟨D.extend hext⟩, heq⟩

/-! ### The directly read clauses -/

section
variable {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {Ao : AEnv} {No Uo : LocSet}
  {K : Con} {L : Atom} {ρ : Pos} {vs : List Val} {t : LTy} {S : Store} {M : MEnv} {i : ℕ}
  {CF : Key → Option Cursor}

theorem dc_complete (hswf : StoreWF DD Θ Sg C A N U M S) (hc : MRes DD Θ M ⟨L, ρ⟩ (.mk i CF)) {τ f : _}
    (hτ : PosTy DD Θ ρ τ) (Df : VWF DD (S ++ [(⟨ρ, i⟩, K)]) ρ (.mk i CF) τ f) :
    SWFComplete DD Θ (Sg ∪ {⟨L, ρ⟩}) M (S ++ [(⟨ρ, i⟩, K)]) := by
  intro l hl
  rcases hl with hl | hl
  · obtain ⟨hdef, τ', c, c', hτ', hc', ⟨Dl⟩⟩ := hswf.complete l hl
    exact ⟨hdef, τ', c, c', hτ', hc', ⟨Dl.extend ⟨_, rfl⟩⟩⟩
  · simp only [Set.mem_singleton_iff] at hl; subst hl
    exact ⟨⟨_, hc⟩, τ, _, f, hτ, hc, ⟨Df⟩⟩

theorem dc_nursery (hM : MEnv.WF DD Θ M) (hswf : StoreWF DD Θ Sg C A N U M S)
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .datacon K ⟨L, ρ⟩ vs, t⟩)
    (hc : MRes DD Θ M ⟨L, ρ⟩ (.mk i CF)) : SWFNursery DD Θ No M (S ++ [(⟨ρ, i⟩, K)]) := by
  intro x hx
  obtain ⟨c, hcx, hnot⟩ := lem_writeonce_datacon hM hswf D hc x hx
  exact ⟨c, hcx, hnot⟩

theorem dc_nurseryCross (hswf : StoreWF DD Θ Sg C A N U M S)
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .datacon K ⟨L, ρ⟩ vs, t⟩) (Sg'' : LocSet) :
    SWFNurseryCross DD Θ Sg'' C Ao No Uo M (S ++ [(⟨ρ, i⟩, K)]) := by
  have hsub := (dc_where D).1
  intro Lx Ly q hx hy hdx hdy τ π₁ π₂ hτ hπ₁ hπ₂ hpre hlt
  exact hswf.nurseryCross Lx Ly q (hsub hx) (hsub hy) hdx hdy τ π₁ π₂ hτ hπ₁ hπ₂ hpre hlt

theorem dc_chains (hswf : StoreWF DD Θ Sg C A N U M S)
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .datacon K ⟨L, ρ⟩ vs, t⟩) {τ : Ty} {f : Cursor}
    (hτ : PosTy DD Θ ρ τ) (hfam : DCFam (DD := DD) (Θ := Θ) Ao No Uo S M K L ρ i CF τ f) (Sg'' : LocSet) :
    SWFChains DD Θ Sg'' C Ao No Uo M (S ++ [(⟨ρ, i⟩, K)]) := by
  obtain ⟨hsub, -, -, -, -, -, -, hobs, -⟩ := dc_where D
  obtain ⟨h1, h2, h3⟩ := hswf.chains
  refine ⟨fun Lx Ly q hx hy hdx hdy => h1 Lx Ly q (hsub hx) (hsub hy) hdx hdy,
    fun lx hlx => h2 lx (hsub hlx), fun q E hE hEN => ?_⟩
  by_cases hin : InFam ρ q
  · obtain ⟨-, -, -, -, hENo, -⟩ := hfam.at hτ hin hE
    exact absurd hEN hENo
  · exact h3 q E ((hobs q _ hin).1 hE) (hsub hEN)

theorem dc_straddler (hswf : StoreWF DD Θ Sg C A N U M S)
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .datacon K ⟨L, ρ⟩ vs, t⟩) {τ : Ty} {f : Cursor}
    (hτ : PosTy DD Θ ρ τ) (hfam : DCFam (DD := DD) (Θ := Θ) Ao No Uo S M K L ρ i CF τ f) (Sg'' : LocSet) :
    SWFStraddler DD Θ Sg'' C Ao No Uo M (S ++ [(⟨ρ, i⟩, K)]) := by
  obtain ⟨hsub, -, -, -, -, -, -, hobs, -⟩ := dc_where D
  intro q E hE Lx hx hspan
  by_cases hin : InFam ρ q
  · -- no member of `N_o` stands below `ρ`, so none spans a family position
    exfalso
    obtain ⟨π', rfl, hπ', -, -, -⟩ := hfam.at hτ hin hE
    obtain ⟨π'', τ'', hne, hτ'', hπ'', hmem⟩ := hspan
    obtain ⟨τR, hR, hτR⟩ := hτ
    obtain ⟨τR', hR', hτ''R⟩ := hτ''
    simp only [Pos.extend] at hR' hτ''R
    rw [hR] at hR'; cases hR'
    have hTA : TypeAt DD τ π' τ'' := (hτR.append π' τ'').1 hτ''R
    have hpath : PathOf DD τ (π' ++ π'') := PathOf.append hTA hπ''
    have hne' : π' ++ π'' ≠ [] := by simp [hne]
    obtain ⟨-, -, -, -, -, -, -, hnone, -⟩ := hfam (π' ++ π'') hpath
    exact hnone hne' _ hmem (by simp [Pos.extend])
  · have hspan' : Spans DD Θ N Lx q := by
      obtain ⟨π'', τ'', hne, hτ'', hπ'', hmem⟩ := hspan
      exact ⟨π'', τ'', hne, hτ'', hπ'', hsub hmem⟩
    exact hswf.straddler q E ((hobs q _ hin).1 hE) Lx (hsub hx) hspan'

theorem dc_entryMax (hwf : WfDecl DD) (hM : MEnv.WF DD Θ M) (hlog : WriteLog (AllocPos DD Θ M) S)
    (hswf : StoreWF DD Θ Sg C A N U M S)
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .datacon K ⟨L, ρ⟩ vs, t⟩)
    (hc : MRes DD Θ M ⟨L, ρ⟩ (.mk i CF)) {τ : Ty} {f : Cursor}
    (hτ : PosTy DD Θ ρ τ) (hfam : DCFam (DD := DD) (Θ := Θ) Ao No Uo S M K L ρ i CF τ f) (Sg'' : LocSet) :
    SWFEntryMax DD Θ Sg'' C Ao No Uo M (S ++ [(⟨ρ, i⟩, K)]) := by
  obtain ⟨hsub, -, -, -, -, -, -, hobs, -⟩ := dc_where D
  intro q E hE Lx hx hdef
  by_cases hin : InFam ρ q
  · obtain ⟨π', rfl, -, rfl, -, hnone⟩ := hfam.at hτ hin hE
    by_cases hπ' : π' = []
    · -- at `ρ`: the entry is `L^ρ`, and lem:ready-nursery bounds every member
      subst hπ'
      simp only [Pos.extend_nil] at hx ⊢
      rw [MGet_eq hM hc]
      exact lem_ready_nursery hwf hM hlog hswf.constraints hswf.nursery hswf.claimsWalk hswf.entryMax D hc hx
    · exact absurd rfl (hnone hπ' _ hx)
  · exact hswf.entryMax q E ((hobs q _ hin).1 hE) Lx (hsub hx) hdef

end

end SoCal
