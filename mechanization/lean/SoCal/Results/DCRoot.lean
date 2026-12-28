/-
lem:preservation-dc, the three results read at `D_root` (the proof's "Where
`D_root` is read"): lem:constructor-restores, cor:constructor-frontier-clear-post
and lem:ancestor-clear, read at the node of `D_root` a rooted `D_step` stands
at, and carried to `D_step`'s own output components.
-/
import SoCal.Results.DCSetup
import SoCal.Results.AncestorClear
import SoCal.Results.AllocSort

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

theorem HasType.datacon_tloc {J : Judg} (D : HasType DD FD Θ J) {K : Con} {l : Loc} {vs : List Val}
    (he : J.e = .datacon K l vs) : J.t.loc = l := by
  cases D with
  | tData => simp only [Expr.datacon.injEq] at he; obtain ⟨-, rfl, -⟩ := he; rfl
  | _ => simp at he

/-- The root readings of lem:preservation-dc, at `D_step`'s outputs. With
`S⁺ = S ++ [(ρ[i], K)]` and `f` the end of the traversal over `S⁺` from
`M(L^ρ) = ⟨i⟩CF` at the type `τ` at `ρ`:
(R1) lem:constructor-restores, at `A_o`, `N_o`, `U_o`;
(R2) cor:constructor-frontier-clear-post;
(R3) lem:ancestor-clear at every proper prefix position of `ρ`. -/
theorem dc_root_facts (hwf : WfDecl DD) {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {Ao : AEnv} {No Uo : LocSet} {K : Con} {L : Atom} {ρ : Pos} {vs : List Val} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .datacon K ⟨L, ρ⟩ vs, t⟩)
    {S : Store} {M : MEnv} (hlog : WriteLog (AllocPos DD Θ M) S) (hswf : StoreWF DD Θ Sg C A N U M S)
    (hM : MEnv.WF DD Θ M) {Lb : Atom} {Rb : Region} {Droot : Node Θ DD FD}
    (hrt : Rooted (Θ := Θ) (DD := DD) (FD := FD) M Lb Rb ⟨_, D⟩ Droot) (hccR : Droot.2.ClauseComplete)
    (hsortR : AEnv.WF DD Θ Droot.1.A)
    {i : ℕ} {CF : Key → Option Cursor} (hc : MRes DD Θ M ⟨L, ρ⟩ (.mk i CF))
    {τ : Ty} (hτ : PosTy DD Θ ρ τ) {f : Cursor} (Df : VWF DD (S ++ [(⟨ρ, i⟩, K)]) ρ (.mk i CF) τ f) :
    -- (R1)
    (∀ π', PathOf DD τ π' → ∃ iπ, (Cursor.mk i CF).proj π' = some iπ ∧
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
            ∀ g, Nonempty (VWF DD (S ++ [(⟨ρ, i⟩, K)]) (ρ.extend π') iπ τu g) → eu.ix πe ≤ g.ix πe)) ∧
    -- (R2)
    (∀ π', PathOf DD τ π' → (f.ix π' : ℤ) > Store.maxIdx (S ++ [(⟨ρ, i⟩, K)]) (ρ.extend π')) ∧
    -- (R3)
    (∀ (ρq : Pos) (α : Path), ρq.extend α = ρ → α ≠ [] →
      ∀ Lx, ((⟨Lx, ρq⟩ : Loc) ∈ N ∨ (⟨Lx, ρq⟩ : Loc) ∈ U) → MDef DD Θ M ⟨Lx, ρq⟩ →
        ∀ cx, MFront DD Θ S M N U ⟨Lx, ρq⟩ cx → cx.ix α ≤ i) := by
  have htl : t.loc = ⟨L, ρ⟩ := D.datacon_tloc rfl
  obtain ⟨-, -, -, -, -, -, hSgR, hCR, hNR, hUR, -, hobsR, hswfR, houtR, hsbR, -⟩ := Rooted.node hrt hswf
  obtain ⟨p, Jn, hp, hrule, hres, hJin, hsubj, hJoN, hJoU, hJoA⟩ := Rooted.node_out hrt
  simp only at hres hsubj hJoN hJoU hJoA hSgR hCR hNR hUR hobsR
  rw [htl] at hres hJoA
  have hrJ : Jn.rule = .tData := by rw [hrule]; cases D; rfl
  have hsubj' : Jn.subject = .inl (.datacon K Jn.resLoc vs) := by rw [hsubj, hres]
  have hsortA : AEnv.WF DD Θ A := Rooted.awf hrt hsortR
  obtain ⟨-, -, -, -, -, -, -, -, ⟨F, hF, -⟩⟩ := dc_where D
  have hAroot : ∃ l, AObs DD Θ Droot.1.A ⟨Jn.resLoc.pos.region, []⟩ (.loc l) := by
    rw [hres]
    obtain ⟨τF, hθF, hFdom⟩ := hsortA _ F hF
    obtain ⟨L₀, hL₀⟩ := Option.isSome_iff_exists.1 ((hFdom []).2 (.nil τF))
    exact ⟨⟨L₀, ⟨ρ.region, []⟩⟩, (hobsR _ _).1 ⟨⟨τF, hθF, .nil τF⟩, Or.inr ⟨F, L₀, hF, hL₀, rfl⟩⟩⟩
  have hJin' : Jn.inSg = Droot.1.Sg ∧ Jn.inC = Droot.1.C ∧ Jn.inA = Droot.1.A ∧ Jn.inN = Droot.1.N ∧
      Jn.inU = Droot.1.U := hJin
  have hc' : MRes DD Θ M Jn.resLoc (.mk i CF) := by rw [hres]; exact hc
  have hτ' : PosTy DD Θ Jn.resLoc.pos τ := by rw [hres]; exact hτ
  have Df' : VWF DD (S ++ [(⟨Jn.resLoc.pos, i⟩, K)]) Jn.resLoc.pos (.mk i CF) τ f := by rw [hres]; exact Df
  have hobsAo : ∀ q o, q.region = ρ.region → (AObs DD Θ Jn.outA q o ↔ AObs DD Θ Ao q o) :=
    fun q o hq => RegionAlloc.aobs_congr rfl (by rw [hq]; exact hJoA) o
  refine ⟨fun π' hπ' => ?_, fun π' hπ' => ?_, fun ρq α hq hα Lx hx hdef cx hcx => ?_⟩
  · obtain ⟨iπ, hiπ, ⟨h1a, h1b⟩, h2, h3, h4, h5, h6⟩ :=
      lem_constructor_restores hwf Droot.2 hccR hlog hswfR hM hsortR hsbR houtR hp hrJ hJin' hAroot hsubj'
        hc' hτ' Df' π' hπ'
    simp only [hres] at h1a h1b h2 h3 h4 h5 h6
    rw [hJoN] at h1b h5
    rw [hJoU] at h6
    exact ⟨iπ, hiπ, (hobsAo (ρ.extend π') _ rfl).1 h1a, h1b, h2, h3, h4, h5, h6⟩
  · have := cor_constructor_frontier_clear_post hwf Droot.2 hccR hlog hswfR hM hsortR hsbR houtR hp hrJ hJin'
      hAroot hsubj' hc' hτ' Df' π' hπ'
    simpa only [hres] using this
  · have hNJ : Jn.resLoc ∈ Droot.1.N := by rw [hres, ← hNR]; exact (dc_where D).2.2.1
    have := lem_ancestor_clear Droot.2 hccR hlog hswfR hM hsortR hsbR houtR hp hrJ hNJ hAroot hc'
      (ρq := ρq) (α := α) (by rw [hres]; exact hq) hα (Lx := Lx) (by rw [← hNR, ← hUR]; exact hx) hdef cx
      (by rw [← hNR, ← hUR]; exact hcx)
    exact this

end SoCal
