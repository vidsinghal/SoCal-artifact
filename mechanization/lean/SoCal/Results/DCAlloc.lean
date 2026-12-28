/-
lem:preservation-dc, output allocation well-formedness (the proof's paragraph
"Output allocation well-formedness"): `S⁺; M ⊢alloc A_o; N_o`.
-/
import SoCal.Results.DCRoot

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- A position in `ρ`'s family reads a path of `ρ`'s own type, and its type is
that path's. -/
theorem InFam.typed {ρ q : Pos} (hq : InFam ρ q) {τ : Ty} (hτ : PosTy DD Θ ρ τ)
    (hreg : RegPath DD Θ q.region q.path) :
    ∃ π', q = ρ.extend π' ∧ PathOf DD τ π' ∧ ∀ τ', PosTy DD Θ q τ' → TypeAt DD τ π' τ' := by
  obtain ⟨π', rfl⟩ := hq.eq_extend
  obtain ⟨τR, hR, hτR⟩ := hτ
  obtain ⟨τR', hR', hp⟩ := hreg
  simp only [Pos.extend] at hR' hp
  rw [hR] at hR'; cases hR'
  obtain ⟨τ₀, h₀, h₁⟩ := PathOf.split hp
  obtain rfl := TypeAt.functional h₀ hτR
  refine ⟨π', rfl, h₁, fun τ' ⟨τR'', hR'', hτ'⟩ => ?_⟩
  simp only [Pos.extend] at hR'' hτ'
  rw [hR] at hR''; cases hR''
  exact (hτR.append π' τ').1 hτ'

/-- lem:preservation-dc: `S⁺; M ⊢alloc A_o; N_o`, from the input's allocation
well-formedness, the where-clause (`dc_where`) and (R1) of `dc_root_facts`. -/
theorem dc_allocWF {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {Ao : AEnv} {No Uo : LocSet} {K : Con} {L : Atom} {ρ : Pos} {vs : List Val} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .datacon K ⟨L, ρ⟩ vs, t⟩)
    {S : Store} {M : MEnv} (hM : MEnv.WF DD Θ M) (halloc : AllocWF DD Θ S M A N)
    {i : ℕ} {CF : Key → Option Cursor} {τ : Ty} (hτ : PosTy DD Θ ρ τ)
    (hR1 : ∀ π', PathOf DD τ π' → ∃ iπ, (Cursor.mk i CF).proj π' = some iπ ∧
      AObs DD Θ Ao (ρ.extend π') (.loc ⟨L, ρ.extend π'⟩) ∧ (⟨L, ρ.extend π'⟩ : Loc) ∉ No ∧
      MRes DD Θ M ⟨L, ρ.extend π'⟩ iπ ∧
      ∀ τ', TypeAt DD τ π' τ' →
        (∃ g, Nonempty (VWF DD (S ++ [(⟨ρ, i⟩, K)]) (ρ.extend π') iπ τ' g)) ∨
          iπ.idx ∉ Store.domAt (S ++ [(⟨ρ, i⟩, K)]) (ρ.extend π')) :
    AllocWF DD Θ (S ++ [(⟨ρ, i⟩, K)]) M Ao No := by
  obtain ⟨hNoN, -, -, -, -, hfam, hAR, hobs, F, hF, hFo⟩ := dc_where D
  obtain ⟨hun, hentry⟩ := halloc
  refine ⟨fun R hR Lx π hπ => ?_, fun q hq E hE => ?_⟩
  · -- item 1: `R` is started in `A_o`; elsewhere `A_o` is `A`
    by_cases hr : R = ρ.region
    · subst hr; rw [hFo] at hR; cases hR
    · rw [hAR R hr] at hR; exact hun R hR Lx π hπ
  · by_cases hin : InFam ρ q
    · -- item 2 in the family: (R1)
      obtain ⟨π', rfl, hπ', hty⟩ := hin.typed hτ hq.2
      obtain ⟨iπ, -, hobsL, hLNo, hres, halt⟩ := hR1 π' hπ'
      obtain rfl := Obs.loc.inj (AObs.functional hE hobsL)
      refine ⟨⟨iπ, hres⟩, fun _ c τ' hc hτ' => ?_, fun h => absurd h hLNo⟩
      obtain rfl := MRes.functional hM hc hres
      exact halt τ' (hty τ' hτ')
    · -- item 2 outside the family: the input's
      have hE' : AObs DD Θ A q (.loc E) := (hobs q _ hin).1 hE
      have hq' : q ∈ AEnv.positions DD Θ A := AObs.loc_mem_positions hE'
      obtain ⟨hdef, ha, hb⟩ := hentry q hq' E hE'
      have hEpos : E.pos = q := AObs.pos hE'
      have hEfam : ¬ InFam ρ E.pos := hEpos ▸ hin
      have hne : q ≠ (⟨ρ, i⟩ : Addr).pos := fun h => hin (h ▸ InFam.self ρ)
      refine ⟨hdef, fun hE₁ c τ' hc hτ' => ?_, fun hE₁ c hc => ?_⟩
      · rcases ha (fun h => hE₁ ((hfam E hEfam).1.2 h)) c τ' hc hτ' with ⟨c', ⟨Dc⟩⟩ | h
        · exact Or.inl ⟨c', ⟨Dc.extend ⟨_, rfl⟩⟩⟩
        · right; rw [Store.domAt_snoc_ne hne]; exact h
      · rw [Store.maxIdx_snoc_ne hne]
        exact hb ((hfam E hEfam).1.1 hE₁) c hc

end SoCal
